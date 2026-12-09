import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCotangent
import LocalDensityMass.Geometry.Smoothening.SmoothCotangentRank
import Mathlib.LinearAlgebra.Basis.Prod

/-! Cotangent-dual/kernel columns followed by Htilde section
columns form a basis of the same stable end module. This is the integral split
frame needed before the determinant-line comparison. -/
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
local instance choCotangentSplitStableEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance choCotangentSplitStableFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

private theorem psi_section_apply (C : L.stableForms D) :
    L.stablePsi D (L.stablePsiSection D C) = C :=
  congrArg (fun f : L.stableForms D →ₗ[A] L.stableForms D => f C)
    (L.stablePsi_section D)

-- The categorical split equivalence has no coordinate equations.
-- This comparison keeps the inclusion and chosen section explicit.
set_option maxHeartbeats 800000 in
private def kernelSplitEquiv :
    (LinearMap.ker (L.stablePsi D) × L.stableForms D) ≃ₗ[A]
      L.stableEnd D where
  toFun z := z.1.val + L.stablePsiSection D z.2
  invFun X := (⟨X + (-1 : A) • L.stablePsiSection D (L.stablePsi D X), by
    change L.stablePsi D
      (X + (-1 : A) • L.stablePsiSection D (L.stablePsi D X)) = 0
    rw [map_add, map_smul, psi_section_apply]
    calc
      L.stablePsi D X + (-1 : A) • L.stablePsi D X =
          ((1 : A) + (-1 : A)) • L.stablePsi D X := by
        rw [add_smul, one_smul]
      _ = 0 := by rw [add_neg_cancel, zero_smul]⟩, L.stablePsi D X)
  left_inv z := by
    rcases z with ⟨v, C⟩
    have hp : L.stablePsi D (v.val + L.stablePsiSection D C) = C := by
      rw [map_add, v.property, psi_section_apply, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change v.val + L.stablePsiSection D C +
        (-1 : A) • L.stablePsiSection D
          (L.stablePsi D (v.val + L.stablePsiSection D C)) = v.val
      rw [hp]
      calc
        v.val + L.stablePsiSection D C + (-1 : A) • L.stablePsiSection D C =
            v.val + ((1 : A) + (-1 : A)) • L.stablePsiSection D C := by
          rw [add_smul, one_smul]
          abel
        _ = v.val := by rw [add_neg_cancel, zero_smul, add_zero]
    · exact hp
  right_inv X := by
    change X + (-1 : A) • L.stablePsiSection D (L.stablePsi D X) +
      L.stablePsiSection D (L.stablePsi D X) = X
    calc
      X + (-1 : A) • L.stablePsiSection D (L.stablePsi D X) +
          L.stablePsiSection D (L.stablePsi D X) =
          X + ((-1 : A) + 1) • L.stablePsiSection D (L.stablePsi D X) := by
        rw [add_smul, one_smul]
        abel
      _ = X := by rw [neg_add_cancel, zero_smul, add_zero]
  map_add' z w := by
    change z.1.val + w.1.val + L.stablePsiSection D (z.2 + w.2) = _
    rw [map_add]
    abel
  map_smul' a z := by
    change a • z.1.val + L.stablePsiSection D (a • z.2) = _
    simp only [map_smul, smul_add, RingHom.id_apply]

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier
  (L.geometricDilatationStage D m)
local instance splitFrameSourceGroup : GrpObj (affine (A := A) B) :=
  (L.geometricDilatationStage D m).group
local notation "M₀" => identityDifferential (A := A) B
local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (VolumeMatrices.symmetricLattice A n)

/-- The identity cotangent dual and Htilde split the same stable T module. -/
def cotangentSplitEquiv :
    ((M₀ →ₗ[A] A) × L.stableForms D) ≃ₗ[A] L.stableEnd D :=
  ((L.cotangentKernelEquiv D m hm).prodCongr
    (LinearEquiv.refl A (L.stableForms D))).trans (kernelSplitEquiv L D)

/-- The two columns are the kernel inclusion and fixed section. -/
theorem cotangentSplitEquiv_apply (ell : M₀ →ₗ[A] A)
    (C : L.stableForms D) :
    L.cotangentSplitEquiv D m hm (ell, C) =
      (L.cotangentKernelEquiv D m hm ell).val + L.stablePsiSection D C := rfl

/-- The quotient component is exactly the psi, with no replacement map. -/
theorem cotangentSplitEquiv_psi (ell : M₀ →ₗ[A] A)
    (C : L.stableForms D) :
    L.stablePsi D (L.cotangentSplitEquiv D m hm (ell, C)) = C := by
  rw [L.cotangentSplitEquiv_apply D m hm, map_add,
    (L.cotangentKernelEquiv D m hm ell).property, psi_section_apply, zero_add]

/-- Internally constructed cotangent-dual and Htilde bases give an integral T basis. -/
def cotangentSplitBasis : Module.Basis (Fin d ⊕ Fin h) A (L.stableEnd D) :=
  ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.prod
    (L.stableFormsBasis D)).map (L.cotangentSplitEquiv D m hm)

/-- First-block columns retain the cotangent/kernel chart. -/
theorem cotangentSplitBasis_inl (i : Fin d) :
    L.cotangentSplitBasis D m hm (Sum.inl i) =
      (L.cotangentKernelEquiv D m hm
        ((L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis i)).val := by
  simp [cotangentSplitBasis, Module.Basis.prod_apply,
    L.cotangentSplitEquiv_apply D m hm]

/-- Second-block columns are the Htilde basis lifted through the same section. -/
theorem cotangentSplitBasis_inr (j : Fin h) :
    L.cotangentSplitBasis D m hm (Sum.inr j) =
      L.stablePsiSection D (L.stableFormsBasis D j) := by
  simp [cotangentSplitBasis, Module.Basis.prod_apply,
    L.cotangentSplitEquiv_apply D m hm]

/-- Every second-block coordinate is the Htilde coordinate of psi(X). -/
theorem cotangentSplitBasis_repr_inr (X : L.stableEnd D) (j : Fin h) :
    (L.cotangentSplitBasis D m hm).repr X (Sum.inr j) =
      (L.stableFormsBasis D).repr (L.stablePsi D X) j := rfl

/-- Kernel-block coordinates are the integral identity cotangent evaluations. -/
theorem cotangentSplitBasis_repr_inl
    (ell : M₀ →ₗ[A] A) (C : L.stableForms D) (i : Fin d) :
    (L.cotangentSplitBasis D m hm).repr
      (L.cotangentSplitEquiv D m hm (ell, C)) (Sum.inl i) =
        ell (L.geometricDilatationSource_integralIdentityBasis D m hm i) := by
  change (L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis.repr
    (((L.cotangentSplitEquiv D m hm).symm
      (L.cotangentSplitEquiv D m hm (ell, C))).1) i = _
  rw [LinearEquiv.symm_apply_apply]
  exact (L.geometricDilatationSource_integralIdentityBasis D m hm).dualBasis_repr ell i

end LocalDensityMass.BasedLattice
