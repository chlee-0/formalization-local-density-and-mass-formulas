import LocalDensityMass.Foundations.LatticeTheory.IntegralInvariantTopIdentity
import LocalDensityMass.Invariants.AmbientRelativeDeterminant
import Mathlib.Order.Preorder.Finite

/-! Evaluate the same invariant top form on the integral kernel.
This uses canonical counit specialization and the exterior dual pairing.
Translation, generic-fibre and physical invariant-measure identifications remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance choInvariantTopStableEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance choInvariantTopStableFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance choInvariantTopSourceGroup : GrpObj (affine (A := A) B) :=
  (L.geometricDilatationStage D m).group
local notation "M₀" => identityDifferential (A := A) B
local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (VolumeMatrices.symmetricLattice A n)

/-- Evaluate a relative top form at the identity on same psi-kernel vectors. -/
def invariantTopEvaluation (formValue : ⋀[B]^d Ω[B⁄A])
    (v : Fin d → LinearMap.ker (L.stablePsi D)) : A :=
  exteriorPower.pairingDual A M₀ d
    (exteriorPower.ιMulti A d (fun i => L.kernelCotangent D m hm (v i)))
    (L.integralInvariantTopIdentity D m formValue)

/-- The invariant generator evaluates to the ordered cotangent determinant. -/
theorem invariantTopEvaluation_form
    (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v =
      Matrix.det (fun i j => L.kernelCotangent D m hm (v j)
        (L.geometricDilatationSource_integralIdentityBasis D m hm i)) := by
  classical
  let s : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp⟩
  have he (i : Fin d) : Set.powersetCard.ofFinEmbEquiv.symm s i = i :=
    (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.apply_eq
  unfold invariantTopEvaluation
  rw [L.integralInvariantTopIdentity_form D m hm]
  change exteriorPower.pairingDual A M₀ d _
    ((L.geometricDilatationSource_integralIdentityBasis D m hm).exteriorPower d s) = _
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply, he]
  rfl

private theorem invariantTopEvaluation_expansion
    (formValue : ⋀[B]^d Ω[B⁄A])
    (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    L.invariantTopEvaluation D m hm formValue v =
      counit (A := A) B (L.integralInvariantTopCoordinate D m hm formValue) *
        L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v := by
  unfold invariantTopEvaluation
  rw [L.integralInvariantTopIdentity_expansion D m hm,
    L.integralInvariantTopIdentity_form D m hm, map_smul]
  rfl

/-- The same invariant generator and kernel columns give the relative determinant factor. -/
theorem invariantTopComparison_relative
    (v : Fin d → LinearMap.ker (L.stablePsi D))
    (X : Fin h → L.stableEnd D) :
    L.relativeDeterminant D m hm (Sum.elim (fun i => (v i).val) X) =
      L.invariantTopEvaluation D m hm (L.integralInvariantTopForm D m hm) v *
        (L.stableFormsBasis D).det (fun j => L.stablePsi D (X j)) := by
  let ell := fun i => L.kernelCotangent D m hm (v i)
  have hf := L.relativeDeterminant_factor D m hm ell X
  have hcols : Sum.elim (fun i => L.cotangentSplitEquiv D m hm (ell i, 0)) X =
      Sum.elim (fun i => (v i).val) X := by
    funext i
    rcases i with i | i
    · change L.cotangentSplitEquiv D m hm (ell i, 0) = (v i).val
      rw [L.cotangentSplitEquiv_apply D m hm, map_zero, add_zero]
      exact congrArg Subtype.val (L.kernelCotangent_rightInverse D m hm (v i))
    · rfl
  rw [hcols] at hf
  rw [L.invariantTopEvaluation_form D m hm]
  exact hf

/-- Every top form has the ambient comparison with its counit coordinate.
The same internally proved unit remains in ambientRelativeScalar. -/
theorem invariantTopComparison_ambient
    (formValue : ⋀[B]^d Ω[B⁄A])
    (v : Fin d → LinearMap.ker (L.stablePsi D))
    (X : Fin h → L.stableEnd D) :
    algebraMap A F (L.ambientFormsMatrix D).det *
        algebraMap A F (L.invariantTopEvaluation D m hm formValue v *
          (L.stableFormsBasis D).det (fun j => L.stablePsi D (X j))) =
      algebraMap A F (counit (A := A) B
        (L.integralInvariantTopCoordinate D m hm formValue)) *
        L.ambientRelativeScalar D m hm *
          algebraMap A F (L.ambientRelativePullback D m hm
            (Sum.elim (fun i => (v i).val) X)) := by
  have hc := L.ambientRelativeDeterminant_comparison D m hm
    (Sum.elim (fun i => (v i).val) X)
  rw [L.invariantTopComparison_relative D m hm, map_mul] at hc
  rw [invariantTopEvaluation_expansion L D m hm, map_mul, map_mul]
  calc
    _ = algebraMap A F (counit (A := A) B
        (L.integralInvariantTopCoordinate D m hm formValue)) *
        (algebraMap A F (L.ambientFormsMatrix D).det *
          (algebraMap A F (L.invariantTopEvaluation D m hm
            (L.integralInvariantTopForm D m hm) v) *
              algebraMap A F ((L.stableFormsBasis D).det
                (fun j => L.stablePsi D (X j))))) := by ac_rfl
    _ = _ := by rw [hc]; ac_rfl

end LocalDensityMass.BasedLattice
