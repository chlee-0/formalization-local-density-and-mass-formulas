import LocalDensityMass.Geometry.WallForm.WallReconstruction

/-! The integral Wall factor and its uniqueness in `lem3b`. The reconstruction uses
the two matrix identities in `eq3f` and the two rank identities in `eq3g`. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {n j : ℕ}
variable (L : BasedLattice A F n) (π : A) (s : ℕ) (hπ : π ≠ 0)
variable (g : NaiveOrthogonal.Point L.gram A) (W : Matrix (Fin n) (Fin j) A)
  (E : Matrix (Fin j) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
variable (hE : IsUnit E.det)
  (hC : WallBlock.coefficients L.gram ((1 - g.matrix) * W) W = π ^ s • E)
  (hZY : ((1 - g.matrix) * W).transpose * L.gram = π ^ s • Y)
local notation "φ" => algebraMap A F

include hπ hE hC hZY in
/-- The endomorphism determined by the two matrix formulas is the unique integral
isometry satisfying them. The rank identity justifies the subtraction of ranks. -/
theorem wallReconstruction_integral (M : Matrix (Fin n) (Fin n) F)
    (hM : L.IsWallReconstruction g W M) :
    ∃! u : NaiveOrthogonal.Point L.gram A,
      M = u.matrix.map φ ∧
      u.matrix = 1 - L.integralWallBlockZ g W * E⁻¹ * Y ∧
      u.inverse = 1 - L.integralWallBlockZ g W * (E⁻¹).transpose * Y ∧
      M = 1 - (φ (π^s))⁻¹ • (((L.integralWallBlockZ g W).map φ) * (E.map φ)⁻¹ * ((L.integralWallBlockZ g W).map φ).transpose * L.gram.map φ) ∧
      (1 - M).rank = j ∧
      (1 - u.inverse.map φ * g.matrix.map φ).rank = (1 - g.matrix.map φ).rank - j ∧
      (1 - u.inverse.map φ * g.matrix.map φ).rank + j = (1 - g.matrix.map φ).rank := by
  let u := L.integralWallBlockPoint π s hπ g W E Y hE hC hZY
  have hMu : M = u.matrix.map φ :=
    L.wallReconstruction_eq_integralWallBlockPoint π s hπ g W E Y hE hC hZY M hM
  have hmat : u.matrix = 1 - L.integralWallBlockZ g W * E⁻¹ * Y :=
    L.integralWallBlockPoint_matrix π s hπ g W E Y hE hC hZY
  have hinv : u.inverse = 1 - L.integralWallBlockZ g W * (E⁻¹).transpose * Y :=
    L.integralWallBlockPoint_inverse π s hπ g W E Y hE hC hZY
  have hfield : M = 1 - (φ (π^s))⁻¹ •
      (((L.integralWallBlockZ g W).map φ) * (E.map φ)⁻¹ * ((L.integralWallBlockZ g W).map φ).transpose * L.gram.map φ) := by
    rw [hMu]
    change (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix = _
    rw [L.integralWallBlockScalarPoint_matrix]
    obtain ⟨ha, _, he, _, _, _, _, hz⟩ :=
      L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
    have hrows : ((L.integralWallBlockZ g W).map φ).transpose * L.gram.map φ = φ (π^s) • Y.map φ := by
      simpa only [← L.integralWallBlockZ_fraction g W] using hz
    rw [WallBlock.factor_full_coefficients (L.gram.map φ) (φ (π^s)) ha
      ((L.integralWallBlockZ g W).map φ) (E.map φ) (Y.map φ) he hrows,
      WallBlock.scaled_inverse _ ha _ he,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  refine ⟨u, ⟨hMu, hmat, hinv, hfield, ?_, ?_, ?_⟩, ?_⟩
  · rw [hMu]
    change (1 - (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).matrix).rank = j
    exact L.integralWallBlockPoint_rank π s hπ g W E Y hE hC hZY
  · change (1 - (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse *
      g.matrix.map φ).rank = (1 - g.matrix.map φ).rank - j
    exact L.integralWallBlockPoint_corrected_rank π s hπ g W E Y hE hC hZY
  · change (1 - (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F).inverse *
      g.matrix.map φ).rank + j = (1 - g.matrix.map φ).rank
    exact L.integralWallBlockPoint_corrected_rank_balance π s hπ g W E Y hE hC hZY
  · intro v hv
    apply NaiveOrthogonal.Point.ext
    · exact hv.2.1.trans hmat.symm
    · exact hv.2.2.1.trans hinv.symm

end LocalDensityMass.BasedLattice
