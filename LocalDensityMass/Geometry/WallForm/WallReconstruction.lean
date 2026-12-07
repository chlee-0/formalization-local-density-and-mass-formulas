import LocalDensityMass.Geometry.WallForm.WallBlock
import LocalDensityMass.Geometry.WallForm.WallBlockRanks
import LocalDensityMass.Geometry.WallForm.WallForm

/-! Reconstruction in `lem3b` and `eq:wall-reconstruction`. The restricted
Wall form determines the field image of the integral block. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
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
local notation "gF" => NaiveOrthogonal.Point.map L.gram (Algebra.ofId A F) g
local notation "ZF" => Matrix.map (L.integralWallBlockZ g W) φ
local notation "WF" => W.map φ
local notation "uF" =>
  NaiveOrthogonal.Point.matrix (L.integralWallBlockScalarPoint π s hπ g W E Y hE hC hZY F)

/-- The column combination, with its moved-space preimage. -/
def wallReconstructionColumn (lam : Fin j → F) : L.wallSpace gF :=
  L.wallImage gF (WF *ᵥ lam)

/-- The typed Wall-space column is literally Z_F lambda. -/
theorem wallReconstructionColumn_val (lam : Fin j → F) :
    (L.wallReconstructionColumn g W lam).val = ZF *ᵥ lam := by
  change (L.wallImage gF (WF *ᵥ lam)).val = ZF *ᵥ lam
  rw [L.wallImage_val, L.integralWallBlockZ_fraction g W, Matrix.mulVec_mulVec]
  rfl

/-- Both conditions of the manuscript reconstruction on the subspace.
The witness is quantified here, not supplied to the existence theorem. -/
def IsWallReconstruction (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ x : Fin n → F, ∃ mu : Fin j → F,
    (1 - M) *ᵥ x = ZF *ᵥ mu ∧
      ∀ lam : Fin j → F,
        L.wallForm gF (L.wallReconstructionColumn g W lam)
            (L.wallReconstructionColumn g W mu) =
          L.wallPairing F (ZF *ᵥ lam) x

include hπ hE hC hZY

/-- Exact restricted Wall coefficients over F, in their order. -/
theorem wallReconstructionColumn_form (lam mu : Fin j → F) :
    L.wallForm gF (L.wallReconstructionColumn g W lam)
        (L.wallReconstructionColumn g W mu) =
      φ (π ^ s) * (lam ⬝ᵥ ((E.map φ) *ᵥ mu)) := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hcoeff : (Matrix.transpose ZF) * L.gram.map φ * WF = φ (π ^ s) • E.map φ := by
    simpa only [WallBlock.coefficients, ← L.integralWallBlockZ_fraction g W] using hc
  change L.wallForm gF (L.wallReconstructionColumn g W lam)
    (L.wallImage gF (WF *ᵥ mu)) = _
  rw [L.wallForm_eq3a, L.wallReconstructionColumn_val g W lam]
  change (L.gram.map φ).toBilin' (ZF *ᵥ lam) (WF *ᵥ mu) = _
  rw [Matrix.toBilin'_apply']
  calc
    (ZF *ᵥ lam) ⬝ᵥ ((L.gram.map φ) *ᵥ (WF *ᵥ mu)) =
        lam ⬝ᵥ ((Matrix.transpose ZF) *ᵥ ((L.gram.map φ) *ᵥ (WF *ᵥ mu))) := by
      rw [Matrix.dotProduct_mulVec lam (Matrix.transpose ZF) _, Matrix.vecMul_transpose]
    _ = lam ⬝ᵥ (((Matrix.transpose ZF) * L.gram.map φ * WF) *ᵥ mu) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = φ (π ^ s) * (lam ⬝ᵥ ((E.map φ) *ᵥ mu)) := by
      rw [hcoeff]
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The same integral factor supplies the reconstruction witness. -/
theorem integralWallBlockPoint_isWallReconstruction :
    L.IsWallReconstruction g W uF := by
  obtain ⟨_, _, he, _, _, _, _, hz⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hrows : (Matrix.transpose ZF) * L.gram.map φ = φ (π ^ s) • Y.map φ := by
    simpa only [← L.integralWallBlockZ_fraction g W] using hz
  intro x
  refine ⟨((E.map φ)⁻¹ * Y.map φ) *ᵥ x, ?_, ?_⟩
  · rw [L.integralWallBlockScalarPoint_matrix π s hπ g W E Y hE hC hZY F]
    change (1 - (1 - ZF * (E.map φ)⁻¹ * Y.map φ)) *ᵥ x =
      ZF *ᵥ (((E.map φ)⁻¹ * Y.map φ) *ᵥ x)
    rw [sub_sub_cancel, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  · intro lam
    rw [L.wallReconstructionColumn_form π s hπ g W E Y hE hC hZY]
    have hcancel : (E.map φ) *ᵥ (((E.map φ)⁻¹ * Y.map φ) *ᵥ x) =
        (Y.map φ) *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ he, Matrix.one_mul]
    rw [hcancel]
    symm
    change (L.gram.map φ).toBilin' (ZF *ᵥ lam) x = _
    rw [Matrix.toBilin'_apply']
    calc
      (ZF *ᵥ lam) ⬝ᵥ ((L.gram.map φ) *ᵥ x) =
          lam ⬝ᵥ ((Matrix.transpose ZF) *ᵥ ((L.gram.map φ) *ᵥ x)) := by
        rw [Matrix.dotProduct_mulVec lam (Matrix.transpose ZF) _, Matrix.vecMul_transpose]
      _ = lam ⬝ᵥ (((Matrix.transpose ZF) * L.gram.map φ) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
      _ = φ (π ^ s) * (lam ⬝ᵥ ((Y.map φ) *ᵥ x)) := by
        rw [hrows]
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Uniqueness uses the derived invertible restricted matrix, not the full space. -/
theorem isWallReconstruction_unique (M : Matrix (Fin n) (Fin n) F)
    (hM : L.IsWallReconstruction g W M) : M = uF := by
  obtain ⟨ha, _, he, _, _, _, _, _⟩ :=
    L.integralWallBlockFraction_rankData π s hπ g W E Y hE hC hZY
  have hu := L.integralWallBlockPoint_isWallReconstruction π s hπ g W E Y hE hC hZY
  have hdiff : 1 - M = 1 - uF := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    obtain ⟨mu, hmu, hpair⟩ := hM x
    obtain ⟨nu, hnu, hpair'⟩ := hu x
    have heq : (E.map φ) *ᵥ mu = (E.map φ) *ᵥ nu := by
      funext r
      have hh := (hpair (Pi.single r 1)).trans (hpair' (Pi.single r 1)).symm
      rw [L.wallReconstructionColumn_form π s hπ g W E Y hE hC hZY (Pi.single r 1) mu,
        L.wallReconstructionColumn_form π s hπ g W E Y hE hC hZY (Pi.single r 1) nu] at hh
      apply mul_left_cancel₀ ha
      simpa only [single_dotProduct, one_mul] using hh
    have hcoeff : mu = nu := by
      have hi := congrArg (fun v => (E.map φ)⁻¹ *ᵥ v) heq
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ he,
        Matrix.one_mulVec] using hi
    rw [hmu, hnu, hcoeff]
  have hm := congrArg (fun B : Matrix (Fin n) (Fin n) F => 1 - B) hdiff
  simpa only [sub_sub_cancel] using hm

/-- The restricted Wall reconstruction exists and is unique. -/
theorem wallReconstruction_existsUnique :
    ∃! M : Matrix (Fin n) (Fin n) F, L.IsWallReconstruction g W M := by
  refine ⟨uF, L.integralWallBlockPoint_isWallReconstruction π s hπ g W E Y hE hC hZY, ?_⟩
  intro M hM
  exact L.isWallReconstruction_unique π s hπ g W E Y hE hC hZY M hM

/-- The reconstruction is the field image of the same integral point from eq3f.
Its inverse and both rank formulas are retained unchanged. -/
theorem wallReconstruction_eq_integralWallBlockPoint (M : Matrix (Fin n) (Fin n) F)
    (hM : L.IsWallReconstruction g W M) :
    M = (L.integralWallBlockPoint π s hπ g W E Y hE hC hZY).matrix.map φ := by
  change M = uF
  exact L.isWallReconstruction_unique π s hπ g W E Y hE hC hZY M hM

end LocalDensityMass.BasedLattice
