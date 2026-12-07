import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelPairTensor
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The coordinate quotient of the whole unit kernel. The extended
counit ideal is used literally, without taking a radical. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCoordinates
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)]

/-- The same target group counit supplies the residual B-action on k. -/
def counitAlgebra : Algebra B k := (counit (A := k) B).toRingHom.toAlgebra
local instance : Algebra B k := counitAlgebra (k := k) B

/-- The full augmentation ideal, not its radical. -/
def augmentation : Ideal B := RingHom.ker (counit (A := k) B).toRingHom
/-- Its extension to the coordinate ring. -/
def extended : Ideal R := (augmentation (k := k) B).map (algebraMap B R)

/-- The counit is split by the base-field scalars. -/
def counitQuotient : (B ⧸ augmentation (k := k) B) ≃ₐ[B] k :=
  Ideal.quotientKerAlgEquivOfRightInverse
    (f := Algebra.ofId B k) (g := algebraMap k B)
    (fun c => (counit (A := k) B).commutes c)

/-- Whole ring quotient equals the tensor with the counit residue.
This is an R-algebra equivalence, including arbitrary nilpotents. -/
def quotientTensor : (R ⧸ extended (k := k) B R) ≃ₐ[R] R ⊗[B] k :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (augmentation (k := k) B)).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R)) (counitQuotient (k := k) B))

theorem quotientTensor_mk (r : R) :
    quotientTensor (k := k) B R (Ideal.Quotient.mk _ r) = r ⊗ₜ[B] (1 : k) := by
  exact (quotientTensor (k := k) B R).commutes r

local instance kernelAffine : IsAffine (Kernel (k := k) B R).left := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) B R)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) B R)).left

/-- Unit pullback compared with the tensor pushout. -/
theorem kernel_square : IsPullback
    (GroupSchemeKernel.inclusion (projection (k := k) B R)).left
    (GroupSchemeKernel.baseProjection (projection (k := k) B R)).left
    (Spec.map (CommRingCat.ofHom (algebraMap B R)))
    (Spec.map (CommRingCat.ofHom (algebraMap B k))) := by
  have h := GroupSchemeKernel.scheme_isPullback (projection (k := k) B R)
  rw [ComponentAffine.extracted_counit] at h
  exact h

def kernelSpecIso : (Kernel (k := k) B R).left ≅ Spec (CommRingCat.of (R ⊗[B] k)) :=
  (kernel_square (k := k) B R).isoIsPullback _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R k))

theorem kernelSpecIso_fst : (kernelSpecIso (k := k) B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[B] k)) =
      (GroupSchemeKernel.inclusion (projection (k := k) B R)).left :=
  (kernel_square (k := k) B R).isoIsPullback_hom_fst _ _ _

/-- The tensor comparison retains the k structure. -/
def kernelIso : Kernel (k := k) B R ≅ affine (A := k) (R ⊗[B] k) := by
  refine Over.isoMk (kernelSpecIso (k := k) B R) ?_
  have ht : (affine (A := k) (R ⊗[B] k)).hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[B] k)) ≫
        (affine (A := k) R).hom := by
    change Spec.map (CommRingCat.ofHom (algebraMap k (R ⊗[B] k))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[B] k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R))
    rw [← Spec.map_comp]
    rfl
  rw [ht, ← Category.assoc, kernelSpecIso_fst]
  exact (GroupSchemeKernel.inclusion (projection (k := k) B R)).w

/-- Both inverse scheme coordinates identify the Gamma of the whole
unit kernel with the residue tensor. -/
def kernelTensor : KernelRing (k := k) B R ≃ₐ[k] R ⊗[B] k :=
  coordinatesEquiv ((ComponentAffine.globalIso (Kernel (k := k) B R)).symm ≪≫
    kernelIso (k := k) B R)

/-- Whole kernel coordinates equal R divided by the entire extended
counit ideal. No Flat/FF/reducedness or quotient certificate is assumed. -/
def kernelQuotient : KernelRing (k := k) B R ≃ₐ[k] R ⧸ extended (k := k) B R :=
  (kernelTensor (k := k) B R).trans ((quotientTensor (k := k) B R).restrictScalars k).symm

/-- The inclusion pulls every coordinate to the same Gamma kernel. -/
def restriction : R →ₐ[k] KernelRing (k := k) B R :=
  coordinates R ((ComponentAffine.globalIso (Kernel (k := k) B R)).inv ≫
    GroupSchemeKernel.inclusion (projection (k := k) B R))

/-- The full coordinate map is the first tensor inclusion. -/
theorem kernelTensor_restriction :
    (kernelTensor (k := k) B R).toAlgHom.comp (restriction (k := k) B R) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] k).restrictScalars k := by
  let e := (ComponentAffine.globalIso (Kernel (k := k) B R)).symm ≪≫ kernelIso (k := k) B R
  have hf : e.inv ≫ ((ComponentAffine.globalIso (Kernel (k := k) B R)).inv ≫
      GroupSchemeKernel.inclusion (projection (k := k) B R)) =
        affineMap ((Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] k).restrictScalars k) := by
    change ((kernelIso (k := k) B R).inv ≫
      (ComponentAffine.globalIso (Kernel (k := k) B R)).hom) ≫ _ = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    apply (cancel_epi (kernelIso (k := k) B R).hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply Over.OverMorphism.ext
    exact (kernelSpecIso_fst (k := k) B R).symm
  have hc := congrArg (coordinates R) hf
  conv_lhs at hc => rw [← affineMap_coordinates (KernelRing (k := k) B R) e.inv]
  rw [coordinates_comp, coordinates_affineMap] at hc
  exact hc

/-- The quotient identifies the entire inclusion map, not only its carrier. -/
theorem kernelQuotient_restriction (r : R) :
    kernelQuotient (k := k) B R (restriction (k := k) B R r) =
      Ideal.Quotient.mk (extended (k := k) B R) r := by
  apply (quotientTensor (k := k) B R).injective
  change (quotientTensor (k := k) B R)
    ((quotientTensor (k := k) B R).symm (kernelTensor (k := k) B R (restriction (k := k) B R r))) = _
  rw [AlgEquiv.apply_symm_apply, quotientTensor_mk]
  exact AlgHom.congr_fun (kernelTensor_restriction (k := k) B R) r

theorem restriction_surjective : Function.Surjective (restriction (k := k) B R) := by
  intro z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (kernelQuotient (k := k) B R z)
  refine ⟨r, (kernelQuotient (k := k) B R).injective ?_⟩
  exact (kernelQuotient_restriction (k := k) B R r).trans hr

/-- Literal equality of whole ideals; no radical or geometric-point replacement. -/
theorem restriction_ker : RingHom.ker (restriction (k := k) B R).toRingHom =
    extended (k := k) B R := by
  ext r
  change restriction (k := k) B R r = 0 ↔ r ∈ extended (k := k) B R
  rw [← (kernelQuotient (k := k) B R).map_eq_zero_iff]
  change kernelQuotient (k := k) B R (restriction (k := k) B R r) = 0 ↔ _
  rw [kernelQuotient_restriction, Ideal.Quotient.eq_zero_iff_mem]

end LocalDensityMass.AffineKernelCoordinates
