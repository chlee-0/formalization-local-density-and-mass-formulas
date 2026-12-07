import LocalDensityMass.Geometry.WallForm.WallBlockRanks

/-! The direct sum of moved spaces in Lemma 3.2, using the Wall block. -/

noncomputable section
open Matrix
namespace LocalDensityMass.BasedLattice

private theorem disjoint_ranges_of_projection {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (D X R P : V →ₗ[K] V)
    (hX : LinearMap.range X ≤ LinearMap.range D)
    (hproj : ∀ v, P (D v) = X v) (hfix : ∀ v, P (X v) = X v)
    (hmove : ∀ v, D v = X v + (R v - X (R v)))
    (hzero : ∀ v, v - X v = 0 → v = 0) :
    Disjoint (LinearMap.range X) (LinearMap.range R) ∧
      LinearMap.range X ⊔ LinearMap.range R = LinearMap.range D := by
  have hrest (v : V) : P (R v - X (R v)) = 0 := by
    have h := hproj v
    rw [hmove v, map_add, hfix v] at h
    exact add_left_cancel (h.trans (add_zero (X v)).symm)
  have hR : LinearMap.range R ≤ LinearMap.range D := by
    rintro _ ⟨v, rfl⟩
    have hv : D v ∈ LinearMap.range D := ⟨v, rfl⟩
    have hx : X v ∈ LinearMap.range D := hX ⟨v, rfl⟩
    have hr : X (R v) ∈ LinearMap.range D := hX ⟨R v, rfl⟩
    have he : D v - X v + X (R v) = R v := by
      rw [hmove v]
      abel
    rw [← he]
    exact (LinearMap.range D).add_mem ((LinearMap.range D).sub_mem hv hx) hr
  refine ⟨Submodule.disjoint_def.mpr ?_, le_antisymm (sup_le hX hR) ?_⟩
  · rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have hp : P (R y) = R y := by rw [hy, ← hx, hfix x]
    have hz := hrest y
    rw [map_sub, hp, hfix] at hz
    rw [← hy]
    exact hzero _ hz
  · rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup.mpr ⟨X (v - R v), ⟨v - R v, rfl⟩, R v, ⟨v, rfl⟩, ?_⟩
    rw [hmove v, map_sub]
    abel

universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] {n j : ℕ}
variable (L : BasedLattice A F n) (π : A) (s : ℕ) (hπ : π ≠ 0)
variable (g : NaiveOrthogonal.Point L.gram A) (W : Matrix (Fin n) (Fin j) A)
    (E : Matrix (Fin j) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
variable (hE : IsUnit E.det)
    (hC : WallBlock.coefficients L.gram ((1-g.matrix)*W) W=π^s • E)
    (hZY : ((1-g.matrix)*W).transpose*L.gram=π^s • Y)

/-- The selected column space is the moved space of the constructed factor.
It and the moved space of the inverse-factor product sum directly to
the moved space, over the fraction field. -/
theorem integralWallBlockPoint_movedSpace :
    let G := g.matrix.map (algebraMap A F)
    let Z := (L.integralWallBlockZ g W).map (algebraMap A F)
    let U := L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F
    let X := LinearMap.range (1-U.matrix).mulVecLin
    let R := LinearMap.range (1-U.inverse*G).mulVecLin
    X = LinearMap.range Z.mulVecLin ∧ Disjoint X R ∧
      X ⊔ R = LinearMap.range (1-G).mulVecLin := by
  let φ := algebraMap A F
  let G := g.matrix.map φ
  let Z := (L.integralWallBlockZ g W).map φ
  let U := L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F
  let D : Matrix (Fin n) (Fin n) F := 1-G
  let X : Matrix (Fin n) (Fin n) F := 1-U.matrix
  let R : Matrix (Fin n) (Fin n) F := 1-U.inverse*G
  let P := L.integralWallBlockFieldProjection π s g W E
  change LinearMap.range X.mulVecLin = LinearMap.range Z.mulVecLin ∧
    Disjoint (LinearMap.range X.mulVecLin) (LinearMap.range R.mulVecLin) ∧
    LinearMap.range X.mulVecLin ⊔ LinearMap.range R.mulVecLin = LinearMap.range D.mulVecLin
  have hZD : Z = D * W.map φ := L.integralWallBlockZ_fraction g W
  have hX : X = Z * ((E.map φ)⁻¹ * Y.map φ) := by
    dsimp only [X, U, Z, φ]
    rw [L.integralWallBlockScalarPoint_matrix, WallBlock.factor, sub_sub_cancel, Matrix.mul_assoc]
  obtain ⟨ha, _, he, _, _, _, hc, hz⟩ := L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hy : Y.map φ * W.map φ = E.map φ :=
    WallBlockRanks.split_equation (L.gram.map φ) G (φ (π^s)) ha (W.map φ) (E.map φ) (Y.map φ) hc hz
  have hXW : X * W.map φ = Z := by
    rw [hX, Matrix.mul_assoc, Matrix.mul_assoc ((E.map φ)⁻¹), hy,
      Matrix.nonsing_inv_mul _ he, Matrix.mul_one]
  have hsource : LinearMap.range X.mulVecLin = LinearMap.range Z.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨((E.map φ)⁻¹ * Y.map φ) *ᵥ v, by
        change Z *ᵥ (((E.map φ)⁻¹ * Y.map φ) *ᵥ v) = X *ᵥ v
        rw [Matrix.mulVec_mulVec, ← hX]⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨W.map φ *ᵥ v, by
        change X *ᵥ (W.map φ *ᵥ v) = Z *ᵥ v
        rw [Matrix.mulVec_mulVec, hXW]⟩
  have hsub : LinearMap.range X.mulVecLin ≤ LinearMap.range D.mulVecLin := by
    rw [hsource]
    rintro _ ⟨v, rfl⟩
    exact ⟨W.map φ *ᵥ v, by
      change D *ᵥ (W.map φ *ᵥ v) = Z *ᵥ v
      rw [Matrix.mulVec_mulVec, ← hZD]⟩
  have hp : P * D = X := L.integralWallBlockFieldProjection_image π s hπ g W E Y hE hC hZY
  have hpp : P * P = P :=
    L.integralWallBlockFieldProjection_idempotent π s hπ g W E Y hE hC hZY
  have hpx : P * X = X := by
    calc
      P * X = P * (P * D) := by rw [hp]
      _ = (P * P) * D := (Matrix.mul_assoc _ _ _).symm
      _ = X := by rw [hpp, hp]
  have hUX : 1 - X = U.matrix := sub_sub_cancel _ _
  have hD : D = X + (1-X)*R := by
    rw [hUX]
    dsimp only [D, X, R]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, U.mul_inverse, Matrix.one_mul]
    abel
  refine ⟨hsource, disjoint_ranges_of_projection D.mulVecLin X.mulVecLin R.mulVecLin
    P.mulVecLin hsub ?_ ?_ ?_ ?_⟩
  · intro v
    change P *ᵥ (D *ᵥ v) = X *ᵥ v
    rw [Matrix.mulVec_mulVec, hp]
  · intro v
    change P *ᵥ (X *ᵥ v) = X *ᵥ v
    rw [Matrix.mulVec_mulVec, hpx]
  · intro v
    change D *ᵥ v = X *ᵥ v + (R *ᵥ v - X *ᵥ (R *ᵥ v))
    calc
      D *ᵥ v = (X + (1-X)*R) *ᵥ v := congrArg (fun M => M *ᵥ v) hD
      _ = X *ᵥ v + (R *ᵥ v - X *ᵥ (R *ᵥ v)) := by
        have hr : (1-X) *ᵥ (R *ᵥ v) = R *ᵥ v - X *ᵥ (R *ᵥ v) := by
          simpa only [Matrix.one_mulVec] using Matrix.sub_mulVec 1 X (R *ᵥ v)
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hr]
  · intro v hv
    have h : U.matrix *ᵥ v = 0 := by
      rw [← hUX, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact hv
    calc
      v = U.inverse *ᵥ (U.matrix *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, U.inverse_mul, Matrix.one_mulVec]
      _ = 0 := by rw [h, Matrix.mulVec_zero]

/-- Taking dimensions of the direct sum gives the rank balance used
in the factorization induction. -/
theorem integralWallBlockPoint_movedSpace_rank_balance :
    let G := g.matrix.map (algebraMap A F)
    let U := L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F
    (1-U.inverse*G).rank + (1-U.matrix).rank = (1-G).rank := by
  let G := g.matrix.map (algebraMap A F)
  let U := L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F
  let X : Matrix (Fin n) (Fin n) F := 1-U.matrix
  let R : Matrix (Fin n) (Fin n) F := 1-U.inverse*G
  let D : Matrix (Fin n) (Fin n) F := 1-G
  have hs := L.integralWallBlockPoint_movedSpace π s hπ g W E Y hE hC hZY
  have hdisj : Disjoint (LinearMap.range X.mulVecLin) (LinearMap.range R.mulVecLin) := hs.2.1
  have hsum : LinearMap.range X.mulVecLin ⊔ LinearMap.range R.mulVecLin =
      LinearMap.range D.mulVecLin := hs.2.2
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range R.mulVecLin)
  rw [hsum, hdisj.eq_bot, finrank_bot, add_zero] at h
  change R.rank + X.rank = D.rank
  exact (Nat.add_comm _ _).trans h.symm

end LocalDensityMass.BasedLattice
