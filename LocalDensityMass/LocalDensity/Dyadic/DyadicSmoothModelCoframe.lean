import LocalDensityMass.Invariants.ScalarHaarModulus
import LocalDensityMass.Invariants.GramFibreIdentityComparison

/-! Haar weights of the two determinant coefficients on the Cho tangent
lattice. The scalar comparison uses the ambient and target bases. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace LocalDensityMass.Manuscript.Section08

universe u

section Tangent

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The stable integral tangent lattice of the Cho model. -/
abbrev choStableTangent : Type u :=
  let ψ : L.stableEnd D →ₗ[A] L.stableForms D := L.stablePsi D
  ↥(LinearMap.ker ψ)

end Tangent

section Coefficients

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The ambient Gram relative form, evaluated on the tangent columns. -/
abbrev choRelativeCoefficient (v : Fin (n * (n - 1) / 2) → choStableTangent L D) : F :=
  L.gramFibreInvariantEvaluation (L.gramFibreMatrixBasis D m hm)
    L.gramFibreFormsBasis 1 (L.gramFibreIdentityColumns D v)

/-- The integral invariant top form evaluated on those same columns. -/
abbrev choCanonicalCoefficient (v : Fin (n * (n - 1) / 2) → choStableTangent L D) : F :=
  algebraMap A F
    (L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v)

end Coefficients

variable {F κ : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [CharZero F] [Field κ] [Fintype κ] [CharP κ 2]

/-- Haar modulus of a field coefficient, extended by zero. -/
def determinantHaarWeight (a : F) : ℝ≥0∞ := by
  classical
  exact if h : a = 0 then 0 else (distribHaarChar F (Units.mk0 a h) : ℝ≥0∞)

private theorem determinantHaarWeight_mul (a b : F) :
    determinantHaarWeight (a * b) = determinantHaarWeight a * determinantHaarWeight b := by
  classical
  by_cases ha : a = 0
  · simp [ha, determinantHaarWeight]
  by_cases hb : b = 0
  · simp [hb, determinantHaarWeight]
  have h : Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb :=
    Units.ext rfl
  rw [determinantHaarWeight, dite_eq_right (mul_ne_zero ha hb), h, map_mul, ENNReal.coe_mul]
  simp only [determinantHaarWeight, dite_eq_right ha, dite_eq_right hb]

local notation "A" => NormedDyadicField.Integers F
local instance coframe_dvr : IsDiscreteValuationRing A := (NormedDyadicField.integer_facts F).2.1

/-- A unit times a depth-`t` uniformizer power has Haar modulus `q^(-t)`. -/
theorem integralCoframeWeight (D : DyadicBase A κ) (t : ℕ) (u : Aˣ) :
    determinantHaarWeight (algebraMap A F ((u : A) * D.uniformizer ^ t)) =
      ENNReal.ofReal (((Nat.card κ : ℝ) ^ t)⁻¹) := by
  classical
  have ha : algebraMap A F ((u : A) * D.uniformizer ^ t) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne
      (mul_ne_zero u.ne_zero (pow_ne_zero t D.uniformizer_irreducible.ne_zero))
  rw [determinantHaarWeight, dite_eq_right ha,
    NormedDyadicField.distribHaarChar_eq_residue_zpow D _ _
      (DVR.value_unit_mul_pow D.uniformizer D.uniformizer_irreducible u t)]
  have hq : 0 < Nat.card κ := Nat.card_pos
  have hq₀ : (Nat.card κ : ℝ≥0) ≠ 0 := (Nat.cast_pos.mpr hq : (0 : ℝ≥0) < Nat.card κ).ne'
  have hqR : (0 : ℝ) < Nat.card κ := Nat.cast_pos.mpr hq
  rw [zpow_neg, zpow_natCast, ENNReal.coe_inv (pow_ne_zero _ hq₀), ENNReal.coe_pow,
    ENNReal.coe_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hqR _),
    ENNReal.ofReal_pow hqR.le, ENNReal.ofReal_natCast]

/-- The inverse comparison scalar contributes the physical factor `q^N`. -/
theorem choRelativeWeight_eq [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (v : Fin (n * (n - 1) / 2) → choStableTangent L D) :
    determinantHaarWeight (choRelativeCoefficient L D m hm v) =
      ((((Nat.card κ : ℝ≥0) ^ L.physicalLatticeExponent D) : ℝ≥0) : ℝ≥0∞) *
        determinantHaarWeight (choCanonicalCoefficient L D m hm v) := by
  classical
  change determinantHaarWeight (L.gramFibreInvariantEvaluation
    (L.gramFibreMatrixBasis D m hm) L.gramFibreFormsBasis 1
    (L.gramFibreIdentityColumns D v)) = _
  rw [L.gramFibreInvariantEvaluation_integral D m hm, determinantHaarWeight_mul]
  congr 1
  rw [determinantHaarWeight,
    dite_eq_right (inv_ne_zero (L.ambientRelativeDeterminant_value D m hm).1),
    L.ambientRelativeScalar_inv_haarModulus D m hm]

end LocalDensityMass.Manuscript.Section08
