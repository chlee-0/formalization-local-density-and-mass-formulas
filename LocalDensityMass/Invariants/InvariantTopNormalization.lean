import LocalDensityMass.Foundations.GroupSchemes.InvariantTopComparison

/-! The ambient determinant on the kernel, evaluated at the identity. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance choInvariantTopNormalization_inst1 : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance choInvariantTopNormalization_inst2 : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance choInvariantTopNormalization_inst3 : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (VolumeMatrices.symmetricLattice A n)

/-- Divide the ambient evaluation by the forms inclusion determinant,
using the section to lift the stable forms basis. -/
def ambientKernelDeterminant
    (v : Fin d → LinearMap.ker (L.stablePsi D)) : F :=
  algebraMap A F (L.ambientRelativePullback D m hm
    (Sum.elim (fun i => (v i).val)
      (fun j => L.stablePsiSection D (L.stableFormsBasis D j)))) /
    algebraMap A F (L.ambientFormsMatrix D).det

private theorem ambientKernelDeterminant_eq_with_lifts
    (v : Fin d → LinearMap.ker (L.stablePsi D))
    (X : Fin h → L.stableEnd D)
    (hX : ∀ j, L.stablePsi D (X j) = L.stableFormsBasis D j) :
    algebraMap A F (L.ambientRelativePullback D m hm
      (Sum.elim (fun i => (v i).val) X)) / algebraMap A F (L.ambientFormsMatrix D).det =
      (L.ambientRelativeScalar D m hm)⁻¹ *
        algebraMap A F (L.invariantTopEvaluation D m hm
          (L.integralInvariantTopForm D m hm) v) := by
  have hc := (L.ambientRelativeDeterminant_value D m hm).1
  have hH : algebraMap A F (L.ambientFormsMatrix D).det ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.ambientCovolume_inclusions D).2.2
  have hdet : (L.stableFormsBasis D).det (fun j => L.stablePsi D (X j)) = 1 := by
    rw [funext hX, Module.Basis.det_self]
  have hcomp := L.invariantTopComparison_ambient D m hm
    (L.integralInvariantTopForm D m hm) v X
  simp only [L.integralInvariantTopCoordinate_form D m hm, hdet,
    map_one, mul_one, one_mul] at hcomp
  apply (div_eq_iff hH).2
  conv_lhs => rw [← one_mul (algebraMap A F (L.ambientRelativePullback D m hm
    (Sum.elim (fun i => (v i).val) X))), ← inv_mul_cancel₀ hc, mul_assoc, ← hcomp]
  ac_rfl

/-- The normalized integral generator gives the ambient quotient on
every ordered family of vectors in the kernel. -/
theorem ambientKernelDeterminant_eq
    (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    L.ambientKernelDeterminant D m hm v =
      (L.ambientRelativeScalar D m hm)⁻¹ *
        algebraMap A F (L.invariantTopEvaluation D m hm
          (L.integralInvariantTopForm D m hm) v) := by
  apply L.ambientKernelDeterminant_eq_with_lifts D m hm
  intro j
  exact congrArg (fun f : L.stableForms D →ₗ[A] L.stableForms D =>
    f (L.stableFormsBasis D j)) (L.stablePsi_section D)

/-- Any other lifts of the same forms basis give this very determinant. -/
theorem ambientKernelDeterminant_of_lifts
    (v : Fin d → LinearMap.ker (L.stablePsi D))
    (X : Fin h → L.stableEnd D)
    (hX : ∀ j, L.stablePsi D (X j) = L.stableFormsBasis D j) :
    algebraMap A F (L.ambientRelativePullback D m hm
      (Sum.elim (fun i => (v i).val) X)) / algebraMap A F (L.ambientFormsMatrix D).det =
      L.ambientKernelDeterminant D m hm v := by
  rw [L.ambientKernelDeterminant_eq D m hm]
  exact L.ambientKernelDeterminant_eq_with_lifts D m hm v X hX

/-- The scalar in the direction from the smooth generator to the ambient
determinant has signed valuation minus the physical exponent. -/
theorem ambientRelativeScalar_inv_value :
    DVR.value D.uniformizer D.uniformizer_irreducible (L.ambientRelativeScalar D m hm)⁻¹ =
      (-(L.physicalLatticeExponent D) : ℤ) := by
  obtain ⟨hne, hvalue⟩ := L.ambientRelativeDeterminant_value D m hm
  rw [DVR.value_inv D.uniformizer D.uniformizer_irreducible _ hne]
  rw [DVR.value, if_neg hne] at hvalue
  exact congrArg (fun z : ℤ => (z : WithTop ℤ))
    (neg_eq_iff_eq_neg.mp (WithTop.coe_inj.mp hvalue))

end LocalDensityMass.BasedLattice
