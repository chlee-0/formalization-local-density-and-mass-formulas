import LocalDensityMass.LocalDensity.Odd.WeightedGramSquareRoot

/-! Right correction of the weighted Gram defect. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

local notation "B" => J.WeightedEndCoordinates R

private def bundleWeighted (X : J.BlockCoordinates R) : B := X

private def correctionAdjoint (X : B) : B :=
  J.bundleWeighted (J.weightedAdjoint (J.weightedEndEntries X))

private theorem correctionAdjoint_mul (X Y : B) :
    J.correctionAdjoint (X * Y) = J.correctionAdjoint Y * J.correctionAdjoint X :=
  congrArg (J.bundleWeighted (R := R))
    (J.weightedAdjoint_weightedMul (J.weightedEndEntries X) (J.weightedEndEntries Y))

private theorem correctionAdjoint_involutive (X : B) :
    J.correctionAdjoint (J.correctionAdjoint X) = X :=
  congrArg (J.bundleWeighted (R := R))
    (J.weightedAdjoint_involutive (J.weightedEndEntries X))

private theorem correctionAdjoint_one :
    J.correctionAdjoint (1 : B) = 1 :=
  congrArg (J.bundleWeighted (R := R)) J.weightedAdjoint_blockIdentity

private theorem correctionAdjoint_sub (X Y : B) :
    J.correctionAdjoint (X - Y) = J.correctionAdjoint X - J.correctionAdjoint Y := by
  have h (U V : J.BlockCoordinates R) :
      J.weightedAdjoint (U - V) = J.weightedAdjoint U - J.weightedAdjoint V := by
    funext i j a b
    simp only [weightedAdjoint, Pi.sub_apply, Matrix.sub_apply]
    ring
  exact congrArg (J.bundleWeighted (R := R)) (h (J.weightedEndEntries X) (J.weightedEndEntries Y))

/-- The normalized defect of the weighted adjoint norm. -/
def weightedGramDefect (X : B) : B :=
  J.correctionAdjoint X * X - 1

/-- The entries record the exact divided Gram defect in normalized rows. -/
theorem weightedGramDefect_apply (X : B) (i j : J.ScaleIndex)
    (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
    J.weightedEndEntries (J.weightedGramDefect X) i j a b =
      algebraMap A R (↑(J.unit a.val)⁻¹ : A) *
        (J.dividedGram (J.weightedEndEntries X) i j a b - J.originalDividedGram i j a b) := by
  let U := J.weightedEndEntries X
  let I : J.BlockCoordinates R := J.blockIdentity
  have h := J.weightedMul_weightedAdjoint_self I i j a b
  change J.weightedMul (J.weightedAdjoint I) I i j a b =
    algebraMap A R (↑(J.unit a.val)⁻¹ : A) * J.originalDividedGram i j a b at h
  have hI : J.weightedAdjoint I = I := J.weightedAdjoint_blockIdentity (R := R)
  rw [hI] at h
  change J.weightedMul J.blockIdentity I i j a b = _ at h
  rw [J.blockIdentity_weightedMul] at h
  change J.weightedMul (J.weightedAdjoint U) U i j a b - I i j a b = _
  rw [J.weightedMul_weightedAdjoint_self, h, mul_sub]

private theorem weightedGramDefect_selfAdjoint (X : B) :
    J.correctionAdjoint (J.weightedGramDefect X) = J.weightedGramDefect X := by
  rw [weightedGramDefect, J.correctionAdjoint_sub, J.correctionAdjoint_mul,
    J.correctionAdjoint_involutive, J.correctionAdjoint_one]

/-- Determinant units with the prescribed bound on defect nilpotence. -/
abbrev WeightedGramCorrectionInputs (R : Type*) [CommRing R] [Algebra A R] (k : ℕ) :=
  {X : J.WeightedEndCoordinates R //
    IsUnit (J.weightedUnitDet (J.weightedEndEntries X)) ∧
      J.weightedGramDefect X ^ (k + 1) = 0}

/-- Self-adjoint defects of the same nilpotence bound. -/
abbrev WeightedGramCorrectionDefects (R : Type*) [CommRing R] [Algebra A R] (k : ℕ) :=
  {E : J.WeightedEndCoordinates R //
    J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E ∧ E ^ (k + 1) = 0}

private theorem weightedDet_isUnit_iff (X : B) :
    IsUnit (J.weightedUnitDet (J.weightedEndEntries X)) ↔ IsUnit X := by
  rw [J.weightedUnitDet_isUnit_iff]
  constructor
  · rintro ⟨Y, hXY, hYX⟩
    exact ⟨⟨X, J.bundleWeighted Y, congrArg (J.bundleWeighted (R := R)) hXY,
      congrArg (J.bundleWeighted (R := R)) hYX⟩, rfl⟩
  · intro h
    exact ⟨J.weightedEndEntries (↑h.unit⁻¹ : B),
      congrArg (J.weightedEndEntries (R := R)) h.mul_val_inv,
      congrArg (J.weightedEndEntries (R := R)) h.val_inv_mul⟩

private theorem weightedGramStabilizer_iff (X : B) :
    J.IsGramStabilizer (J.weightedEndEntries X) ↔
      IsUnit X ∧ J.correctionAdjoint X * X = 1 := by
  constructor
  · intro h
    exact ⟨(J.weightedDet_isUnit_iff X).1 h.1, congrArg (J.bundleWeighted (R := R))
      ((J.dividedGram_eq_iff_weightedAdjoint (J.weightedEndEntries X)).1 h.2)⟩
  · intro h
    exact ⟨(J.weightedDet_isUnit_iff X).2 h.1,
      (J.dividedGram_eq_iff_weightedAdjoint (J.weightedEndEntries X)).2
        (congrArg (J.weightedEndEntries (R := R)) h.2)⟩

private def correctionDefect {k : ℕ} (X : J.WeightedGramCorrectionInputs R k) :
    J.WeightedGramCorrectionDefects R k :=
  ⟨J.weightedGramDefect X.val, congrArg (J.weightedEndEntries (R := R))
    (J.weightedGramDefect_selfAdjoint X.val), X.property.2⟩

private def correctionRootUnit {half : R} (hhalf : half + half = 1)
    {k : ℕ} (E : J.WeightedGramCorrectionDefects R k) : Bˣ :=
  ((J.weightedDet_isUnit_iff _).1
    (J.weightedNilpotentSquareRoot_det_isUnit hhalf E.val k E.property.2)).unit

private theorem correctionRoot_val {half : R} (hhalf : half + half = 1)
    {k : ℕ} (E : J.WeightedGramCorrectionDefects R k) :
    (J.correctionRootUnit hhalf E : B) = J.weightedNilpotentSquareRoot half E.val k :=
  IsUnit.unit_spec _

private theorem correctionRoot_square {half : R} (hhalf : half + half = 1)
    {k : ℕ} (E : J.WeightedGramCorrectionDefects R k) :
    (J.correctionRootUnit hhalf E : B) * (J.correctionRootUnit hhalf E : B) = 1 + E.val := by
  rw [J.correctionRoot_val]
  exact congrArg (J.bundleWeighted (R := R))
    (J.weightedNilpotentSquareRoot_mul_self hhalf E.val k E.property.2)

private theorem correctionRoot_adjoint {half : R} (hhalf : half + half = 1)
    {k : ℕ} (E : J.WeightedGramCorrectionDefects R k) :
    J.correctionAdjoint (J.correctionRootUnit hhalf E : B) =
      (J.correctionRootUnit hhalf E : B) := by
  rw [J.correctionRoot_val]
  exact congrArg (J.bundleWeighted (R := R))
    (J.weightedNilpotentSquareRoot_adjoint half E.val E.property.1 k)

private theorem correctionAdjoint_inv_unit (P : Bˣ) (h : J.correctionAdjoint (P : B) = P) :
    J.correctionAdjoint (↑P⁻¹ : B) = (↑P⁻¹ : B) := by
  have h' := congrArg (J.correctionAdjoint (R := R)) P.mul_inv
  rw [J.correctionAdjoint_mul, h, J.correctionAdjoint_one] at h'
  calc
    _ = J.correctionAdjoint (↑P⁻¹ : B) * ((P : B) * (↑P⁻¹ : B)) := by
      rw [P.mul_inv, mul_one]
    _ = _ := by rw [← mul_assoc, h', one_mul]

private def weightedGramCorrect {half : R} (hhalf : half + half = 1)
    {k : ℕ} (X : J.WeightedGramCorrectionInputs R k) :
    {U : J.BlockCoordinates R // J.IsGramStabilizer U} := by
  let E := J.correctionDefect X
  let P := J.correctionRootUnit hhalf E
  let Z : B := X.val * (↑P⁻¹ : B)
  refine ⟨J.weightedEndEntries Z, (J.weightedGramStabilizer_iff Z).2 ⟨?_, ?_⟩⟩
  · exact ((J.weightedDet_isUnit_iff X.val).1 X.property.1).mul P⁻¹.isUnit
  · have hnorm : J.correctionAdjoint X.val * X.val = 1 + E.val := by
      change _ = 1 + (J.correctionAdjoint X.val * X.val - 1)
      abel
    have hP := J.correctionRoot_adjoint hhalf E
    calc
      J.correctionAdjoint Z * Z =
          (↑P⁻¹ : B) * (J.correctionAdjoint X.val * X.val) * (↑P⁻¹ : B) := by
        dsimp [Z]
        rw [J.correctionAdjoint_mul, J.correctionAdjoint_inv_unit P hP]
        simp only [mul_assoc]
      _ = _ := by
        rw [hnorm, ← J.correctionRoot_square hhalf E]
        change (↑P⁻¹ : B) * ((P : B) * (P : B)) * (↑P⁻¹ : B) = 1
        rw [← mul_assoc, P.inv_mul, one_mul, P.mul_inv]

private theorem restoredGramDefect {half : R} (hhalf : half + half = 1) {k : ℕ}
    (U : {U : J.BlockCoordinates R // J.IsGramStabilizer U})
    (E : J.WeightedGramCorrectionDefects R k) :
    J.weightedGramDefect (J.bundleWeighted U.val * (J.correctionRootUnit hhalf E : B)) = E.val := by
  let Z := J.bundleWeighted U.val
  let P := J.correctionRootUnit hhalf E
  have hZ : J.correctionAdjoint Z * Z = 1 := ((J.weightedGramStabilizer_iff Z).1 U.property).2
  change J.correctionAdjoint (Z * (P : B)) * (Z * (P : B)) - 1 = E.val
  have hnorm : J.correctionAdjoint (Z * (P : B)) * (Z * (P : B)) = (P : B) * (P : B) := by
    rw [J.correctionAdjoint_mul]
    change (J.correctionAdjoint (P : B) * J.correctionAdjoint Z) * (Z * (P : B)) = _
    rw [J.correctionRoot_adjoint hhalf E]
    change ((P : B) * J.correctionAdjoint Z) * (Z * (P : B)) = _
    rw [mul_assoc, ← mul_assoc (J.correctionAdjoint Z), hZ, one_mul]
  rw [hnorm, J.correctionRoot_square hhalf E]
  abel

private def weightedGramRestore {half : R} (hhalf : half + half = 1) {k : ℕ}
    (U : {U : J.BlockCoordinates R // J.IsGramStabilizer U})
    (E : J.WeightedGramCorrectionDefects R k) : J.WeightedGramCorrectionInputs R k := by
  let Z := J.bundleWeighted U.val
  let P := J.correctionRootUnit hhalf E
  refine ⟨Z * (P : B), (J.weightedDet_isUnit_iff _).2 ?_, ?_⟩
  · exact ((J.weightedGramStabilizer_iff Z).1 U.property).1.mul P.isUnit
  · change J.weightedGramDefect (J.bundleWeighted U.val * (J.correctionRootUnit hhalf E : B)) ^
      (k + 1) = 0
    rw [J.restoredGramDefect hhalf U E]
    exact E.property.2

/-- Right correction splits the determinant units with bounded
nilpotent defect into stabilizer points and the defects. -/
def weightedGramCorrectionEquiv {half : R} (hhalf : half + half = 1) (k : ℕ) :
    J.WeightedGramCorrectionInputs R k ≃
      {U : J.BlockCoordinates R // J.IsGramStabilizer U} × J.WeightedGramCorrectionDefects R k where
  toFun X := (J.weightedGramCorrect hhalf X, J.correctionDefect X)
  invFun Y := J.weightedGramRestore hhalf Y.1 Y.2
  left_inv X := by
    apply Subtype.ext
    let P := J.correctionRootUnit hhalf (J.correctionDefect X)
    change (X.val * (↑P⁻¹ : B)) * (P : B) = X.val
    rw [mul_assoc, P.inv_mul, mul_one]
  right_inv Y := by
    rcases Y with ⟨U, E⟩
    have hE : J.correctionDefect (J.weightedGramRestore hhalf U E) = E :=
      Subtype.ext (J.restoredGramDefect hhalf U E)
    apply Prod.ext
    · apply Subtype.ext
      let P := J.correctionRootUnit hhalf E
      let Q := J.correctionRootUnit hhalf (J.correctionDefect (J.weightedGramRestore hhalf U E))
      have hQ : Q = P := congrArg (J.correctionRootUnit hhalf) hE
      have hmul : (J.bundleWeighted U.val * (P : B)) * (↑Q⁻¹ : B) = J.bundleWeighted U.val := by
        rw [hQ, mul_assoc, P.mul_inv, mul_one]
      exact congrArg (J.weightedEndEntries (R := R)) hmul
    · exact hE

/-- The second factor of correction is exactly the normalized defect. -/
theorem weightedGramCorrectionEquiv_defect {half : R} (hhalf : half + half = 1) (k : ℕ)
    (X : J.WeightedGramCorrectionInputs R k) :
    ((J.weightedGramCorrectionEquiv hhalf k X).2).val = J.weightedGramDefect X.val :=
  rfl

end LocalDensity.Odd.JordanBasis
