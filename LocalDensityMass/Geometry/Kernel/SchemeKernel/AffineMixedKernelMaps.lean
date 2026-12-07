import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineMixedKernelTensor
import Mathlib.RingTheory.Flat.Basic

/-! Tensor MAP compatibility. The self kernel uses the
projection Spec R -> Spec D; its comparison to the composite map is constructed,
not supplied. Whole kernels, both maps and both coordinate triangles remain. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineMixedKernelMaps
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (D B R : Type u) [CommRing D] [CommRing B] [CommRing R]
  [Algebra k D] [Algebra k B] [Algebra k R] [Algebra D B] [algebraDR : Algebra D R] [Algebra B R]
  [IsScalarTower k D B] [towerkDR : IsScalarTower k D R] [IsScalarTower k B R] [towerDBR : IsScalarTower D B R]
  [GrpObj (affine (A := k) D)] [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)] [IsMonHom (projection (k := k) D B)]
include B in
theorem nativeProjectionHom : IsMonHom (projection (k := k) D R) := by
  rw [← AffineMixedKernelTensor.composite_eq (k := k) D B R]
  infer_instance
variable [IsMonHom (projection (k := k) D R)]
local instance kernelAffine : IsAffine (Kernel (k := k) D R).left := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) D R)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) D R)).left
local instance targetKernelAffine : IsAffine (Kernel (k := k) D B).left := by
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) D B)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) D B)).left

/-- Map of the whole kernels,using its scalar triangle. -/
def kernelMap : Kernel (k := k) D R ⟶ Kernel (k := k) D B :=
  GroupSchemeKernel.lift (projection (k := k) D B)
    (GroupSchemeKernel.inclusion (projection (k := k) D R) ≫ projection (k := k) B R) (by
      rw [Category.assoc,AffineMixedKernelTensor.composite_eq,GroupSchemeKernel.inclusion_identity])
theorem kernelMap_inclusion : kernelMap (k := k) D B R ≫
    GroupSchemeKernel.inclusion (projection (k := k) D B) =
      GroupSchemeKernel.inclusion (projection (k := k) D R) ≫ projection (k := k) B R :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem kernelMap_isMonHom :
    letI := GroupSchemeKernel.groupObject (projection (k := k) D R)
    letI := GroupSchemeKernel.groupObject (projection (k := k) D B)
    IsMonHom (kernelMap (k := k) D B R) := by
  letI := GroupSchemeKernel.groupObject (projection (k := k) D R)
  letI := GroupSchemeKernel.groupObject (projection (k := k) D B)
  letI := GroupSchemeKernel.inclusion_isMonHom (projection (k := k) D R)
  exact GroupSchemeKernel.lift_isMonHom _ _ _

/-- Whole coordinate map via both Gamma-Spec maps. -/
def kernelCoordinates : KernelRing (k := k) D B →ₐ[k] KernelRing (k := k) D R :=
  coordinates _ ((ComponentAffine.globalIso (Kernel (k := k) D R)).inv ≫
    kernelMap (k := k) D B R ≫ (ComponentAffine.globalIso (Kernel (k := k) D B)).hom)

theorem kernelCoordinates_triangle :
    (ComponentAffine.globalIso (Kernel (k := k) D R)).hom.left ≫
      Spec.map (CommRingCat.ofHom (kernelCoordinates (k := k) D B R).toRingHom) =
    (kernelMap (k := k) D B R).left ≫ (ComponentAffine.globalIso (Kernel (k := k) D B)).hom.left := by
  have h := congrArg (fun f => f.left) (affineMap_coordinates _
    ((ComponentAffine.globalIso (Kernel (k := k) D R)).inv ≫ kernelMap (k := k) D B R ≫
      (ComponentAffine.globalIso (Kernel (k := k) D B)).hom))
  change Spec.map (CommRingCat.ofHom (kernelCoordinates (k := k) D B R).toRingHom) = _ at h
  rw [h,← Category.assoc]
  simpa using congrArg (fun f => f.left) (Iso.hom_inv_id_assoc
    (ComponentAffine.globalIso (Kernel (k := k) D R))
    (kernelMap (k := k) D B R ≫ (ComponentAffine.globalIso (Kernel (k := k) D B)).hom))

def pairMap : GroupKernelPair.object (projection (k := k) D R) ⟶
    GroupMixedKernelPair.object (projection (k := k) B R) (projection (k := k) D B) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ projection (k := k) B R) (by
    rw [Category.assoc,AffineMixedKernelTensor.composite_eq,pullback.condition])
theorem pairMap_fst : pairMap (k := k) D B R ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _
theorem pairMap_snd : pairMap (k := k) D B R ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ projection (k := k) B R := pullback.lift_snd _ _ _

def productMap : affine (A := k) R ⊗ Kernel (k := k) D R ⟶
    affine (A := k) R ⊗ Kernel (k := k) D B :=
  lift (fst _ _) (snd _ _ ≫ kernelMap (k := k) D B R)
theorem productMap_fst : productMap (k := k) D B R ≫ fst _ _ = fst _ _ := lift_fst _ _
theorem productMap_snd : productMap (k := k) D B R ≫ snd _ _ =
    snd _ _ ≫ kernelMap (k := k) D B R := lift_snd _ _

/-- Self projection and the composite give the same square. -/
theorem square_inverse : pairMap (k := k) D B R ≫
    (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv =
    (GroupKernelPair.iso (projection (k := k) D R)).inv ≫ productMap (k := k) D B R := by
  change pairMap (k := k) D B R ≫
    GroupMixedKernelPair.fromPair (projection (k := k) B R) (projection (k := k) D B) =
    GroupKernelPair.fromPair (projection (k := k) D R) ≫ productMap (k := k) D B R
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,GroupMixedKernelPair.fromPair_fst,pairMap_fst,Category.assoc,
      productMap_fst,GroupKernelPair.fromPair_fst]
  · letI := GroupSchemeKernel.inclusion_mono (projection (k := k) D B)
    apply (cancel_mono (GroupSchemeKernel.inclusion (projection (k := k) D B))).mp
    rw [Category.assoc,Category.assoc,GroupMixedKernelPair.fromPair_difference,
      Category.assoc,Category.assoc,← Category.assoc (productMap (k := k) D B R),
      productMap_snd,Category.assoc,kernelMap_inclusion,
      ← Category.assoc,← Category.assoc,GroupKernelPair.fromPair_snd,
      GroupKernelPair.differenceLift_inclusion]
    simp only [GroupMixedKernelPair.difference,GroupKernelPair.difference,MonObj.comp_mul,
      GrpObj.comp_inv,← Category.assoc,pairMap_fst,pairMap_snd,MonObj.mul_comp,GrpObj.inv_comp]

/-- Scalar base change of the coefficient homomorphism. -/
def coefficientMap : R ⊗[D] B →ₐ[D] R ⊗[D] R :=
  Algebra.TensorProduct.map (AlgHom.id D R) (IsScalarTower.toAlgHom D B R)
/-- Base-field tensor of the whole kernel coordinate map. -/
def kernelTensorMap : R ⊗[k] KernelRing (k := k) D B →ₐ[k] R ⊗[k] KernelRing (k := k) D R :=
  Algebra.TensorProduct.map (AlgHom.id k R) (kernelCoordinates (k := k) D B R)

theorem pairSpecIso_snd : (AffineMixedKernelTensor.pairSpecIso (k := k) D B R).hom ≫
    (pullback.snd (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[D] R ⊗[D] B).toRingHom) :=
  (AffineMixedKernelTensor.pair_square (k := k) D B R).isoIsPullback_inv_snd _ _ _
theorem selfPairSpecIso_snd : (AffineKernelPairTensor.pairSpecIso (k := k) D R).hom ≫
    (pullback.snd (projection (k := k) D R) (projection (k := k) D R)).left =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[D] R ⊗[D] R).toRingHom) :=
  ((IsPullback.of_hasPullback (projection (k := k) D R) (projection (k := k) D R)).map
    (Over.forget _)).isoIsPullback_inv_snd _ _ _

theorem coefficientMap_square :
    Spec.map (CommRingCat.ofHom (coefficientMap D B R).toRingHom) ≫
      (AffineMixedKernelTensor.pairSpecIso (k := k) D B R).hom =
    (AffineKernelPairTensor.pairSpecIso (k := k) D R).hom ≫ (pairMap (k := k) D B R).left := by
  have hf : (pairMap (k := k) D B R).left ≫
      (pullback.fst (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left =
      (pullback.fst (projection (k := k) D R) (projection (k := k) D R)).left :=
    congrArg (fun f => f.left) (pairMap_fst (k := k) D B R)
  have hg : (pairMap (k := k) D B R).left ≫
      (pullback.snd (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left =
      (pullback.snd (projection (k := k) D R) (projection (k := k) D R)).left ≫
        (projection (k := k) B R).left :=
    congrArg (fun f => f.left) (pairMap_snd (k := k) D B R)
  apply (AffineMixedKernelTensor.pair_square (k := k) D B R).hom_ext
  · rw [Category.assoc,AffineMixedKernelTensor.pairSpecIso_fst,Category.assoc,hf,
      AffineKernelPairTensor.pairSpecIso_fst,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    simp [coefficientMap]
  · rw [Category.assoc,pairSpecIso_snd,Category.assoc,hg,← Category.assoc,
      selfPairSpecIso_snd,← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[D] R ⊗[D] R).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B R))
    rw [← Spec.map_comp]
    congr 1

theorem productSpecIso_snd : (AffineMixedKernelTensor.productSpecIso (k := k) D B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      KernelRing (k := k) D B →ₐ[k] R ⊗[k] KernelRing (k := k) D B).toRingHom) =
    (snd (affine (A := k) R) (Kernel (k := k) D B)).left ≫
      (ComponentAffine.globalIso (Kernel (k := k) D B)).hom.left :=
  (AffineMixedKernelTensor.product_square (k := k) D B R).isoIsPullback_hom_snd _ _ _
theorem selfProductSpecIso_snd : (AffineKernelPairTensor.productSpecIso (k := k) D R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      KernelRing (k := k) D R →ₐ[k] R ⊗[k] KernelRing (k := k) D R).toRingHom) =
    (snd (affine (A := k) R) (Kernel (k := k) D R)).left ≫
      (ComponentAffine.globalIso (Kernel (k := k) D R)).hom.left :=
  (AffineKernelPairTensor.product_square (k := k) D R).isoIsPullback_hom_snd _ _ _

theorem kernelTensorMap_square :
    (AffineKernelPairTensor.productSpecIso (k := k) D R).hom ≫
      Spec.map (CommRingCat.ofHom (kernelTensorMap (k := k) D B R).toRingHom) =
    (productMap (k := k) D B R).left ≫ (AffineMixedKernelTensor.productSpecIso (k := k) D B R).hom := by
  apply (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k R (KernelRing (k := k) D B))).hom_ext
  · rw [Category.assoc,← Spec.map_comp]
    have h : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        R →+* R ⊗[k] KernelRing (k := k) D B) ≫
        CommRingCat.ofHom (kernelTensorMap (k := k) D B R).toRingHom =
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          R →+* R ⊗[k] KernelRing (k := k) D R) := by
      apply CommRingCat.hom_ext
      ext r
      simp [kernelTensorMap]
    rw [h,AffineKernelPairTensor.productSpecIso_fst,Category.assoc,
      AffineMixedKernelTensor.productSpecIso_fst]
    exact (congrArg (fun f => f.left) (productMap_fst (k := k) D B R)).symm
  · rw [Category.assoc,← Spec.map_comp]
    have h : CommRingCat.ofHom (Algebra.TensorProduct.includeRight : KernelRing (k := k) D B →ₐ[k]
        R ⊗[k] KernelRing (k := k) D B).toRingHom ≫
        CommRingCat.ofHom (kernelTensorMap (k := k) D B R).toRingHom =
        CommRingCat.ofHom (kernelCoordinates (k := k) D B R).toRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight : KernelRing (k := k) D R →ₐ[k]
          R ⊗[k] KernelRing (k := k) D R).toRingHom := by
      apply CommRingCat.hom_ext
      ext c
      simp [kernelTensorMap]
    rw [h,Spec.map_comp,← Category.assoc,selfProductSpecIso_snd,Category.assoc,
      kernelCoordinates_triangle,Category.assoc,productSpecIso_snd]
    have hp : (productMap (k := k) D B R).left ≫
        (snd (affine (A := k) R) (Kernel (k := k) D B)).left =
        (snd (affine (A := k) R) (Kernel (k := k) D R)).left ≫
          (kernelMap (k := k) D B R).left :=
      congrArg (fun f => f.left) (productMap_snd (k := k) D B R)
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ (ComponentAffine.globalIso (Kernel (k := k) D B)).hom.left) hp.symm

/-- Entire Spec square, not only the first factor or points. -/
theorem comparison_square :
    Spec.map (CommRingCat.ofHom (coefficientMap D B R).toRingHom) ≫
      (AffineMixedKernelTensor.mixedSpecIso (k := k) D B R).hom =
    (AffineKernelPairTensor.kernelPairSpecIso (k := k) D R).hom ≫
      Spec.map (CommRingCat.ofHom (kernelTensorMap (k := k) D B R).toRingHom) := by
  have h : (pairMap (k := k) D B R).left ≫
      (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv.left =
      (GroupKernelPair.iso (projection (k := k) D R)).inv.left ≫ (productMap (k := k) D B R).left :=
    congrArg (fun f => f.left) (square_inverse (k := k) D B R)
  change _ ≫ ((AffineMixedKernelTensor.pairSpecIso (k := k) D B R).hom ≫
    (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv.left ≫
    (AffineMixedKernelTensor.productSpecIso (k := k) D B R).hom) =
    ((AffineKernelPairTensor.pairSpecIso (k := k) D R).hom ≫
      (GroupKernelPair.iso (projection (k := k) D R)).inv.left ≫
      (AffineKernelPairTensor.productSpecIso (k := k) D R).hom) ≫ _
  calc
    _ = (AffineKernelPairTensor.pairSpecIso (k := k) D R).hom ≫
        ((pairMap (k := k) D B R).left ≫
          (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv.left) ≫
        (AffineMixedKernelTensor.productSpecIso (k := k) D B R).hom := by
      rw [← Category.assoc,← Category.assoc,coefficientMap_square]
      simp only [Category.assoc]
    _ = _ := by rw [h]; simp only [Category.assoc]; rw [kernelTensorMap_square]

/-- Spec of the extracted whole inverse coordinate equivalence. -/
theorem coordinatesEquiv_spec {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (e : affine (A := A) S ≅ affine (A := A) T) :
    Spec.map (CommRingCat.ofHom (AffineKernelPairTensor.coordinatesEquiv e).toRingHom) = e.inv.left := by
  exact congrArg (fun f => f.left) (affineMap_coordinates S e.inv)

/-- Both entire algebra maps commute through the same R-equivalences. -/
theorem tensorMap_triangle :
    (AffineKernelPairTensor.tensorEquiv (k := k) D R).toRingHom.comp
      (coefficientMap D B R).toRingHom =
    (kernelTensorMap (k := k) D B R).toRingHom.comp
      (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).toRingHom := by
  have hs := coordinatesEquiv_spec (AffineKernelPairTensor.relativeIso (k := k) D R)
  have hm := coordinatesEquiv_spec (AffineMixedKernelTensor.relativeIso (k := k) D B R)
  change Spec.map (CommRingCat.ofHom (AffineKernelPairTensor.tensorEquiv (k := k) D R).toRingHom) =
    (AffineKernelPairTensor.kernelPairSpecIso (k := k) D R).inv at hs
  change Spec.map (CommRingCat.ofHom (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).toRingHom) =
    (AffineMixedKernelTensor.mixedSpecIso (k := k) D B R).inv at hm
  have h : CommRingCat.ofHom ((AffineKernelPairTensor.tensorEquiv (k := k) D R).toRingHom.comp
        (coefficientMap D B R).toRingHom) =
      CommRingCat.ofHom ((kernelTensorMap (k := k) D B R).toRingHom.comp
        (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).toRingHom) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (coefficientMap D B R).toRingHom ≫
        CommRingCat.ofHom (AffineKernelPairTensor.tensorEquiv (k := k) D R).toRingHom) =
      Spec.map (CommRingCat.ofHom (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).toRingHom ≫
        CommRingCat.ofHom (kernelTensorMap (k := k) D B R).toRingHom)
    rw [Spec.map_comp,Spec.map_comp,hs,hm]
    apply (cancel_mono (AffineMixedKernelTensor.mixedSpecIso (k := k) D B R).hom).mp
    rw [Category.assoc,comparison_square,← Category.assoc,Iso.inv_hom_id,Category.id_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg (fun f => f.hom) h

/-- The inverse coordinate triangle retains the entire same maps. -/
theorem tensorMap_triangle_inverse :
    (coefficientMap D B R).toRingHom.comp
      (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm.toRingHom =
    (AffineKernelPairTensor.tensorEquiv (k := k) D R).symm.toRingHom.comp
      (kernelTensorMap (k := k) D B R).toRingHom := by
  apply RingHom.ext
  intro z
  apply (AffineKernelPairTensor.tensorEquiv (k := k) D R).injective
  have h := RingHom.congr_fun (tensorMap_triangle (k := k) D B R)
    ((AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm z)
  change (AffineKernelPairTensor.tensorEquiv (k := k) D R)
    (coefficientMap D B R ((AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm z)) =
    (AffineKernelPairTensor.tensorEquiv (k := k) D R)
      ((AffineKernelPairTensor.tensorEquiv (k := k) D R).symm (kernelTensorMap (k := k) D B R z))
  rw [AlgEquiv.apply_symm_apply]
  change (AffineKernelPairTensor.tensorEquiv (k := k) D R)
    (coefficientMap D B R ((AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm z)) =
    kernelTensorMap (k := k) D B R
      ((AffineMixedKernelTensor.tensorEquiv (k := k) D B R)
        ((AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm z)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

/-- Flat scalar base change preserves the coefficient injection. -/
theorem coefficientMap_injective [Module.Flat D R] (hinj : Function.Injective (algebraMap B R)) :
    Function.Injective (coefficientMap D B R) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := R)
    (IsScalarTower.toAlgHom D B R).toLinearMap hinj

/-- Two inverse comparisons transport the injection to the
entire base-field tensor of the whole kernel map. -/
theorem kernelTensorMap_injective [Module.Flat D R] (hinj : Function.Injective (algebraMap B R)) :
    Function.Injective (kernelTensorMap (k := k) D B R) := by
  intro x y h
  apply (AffineMixedKernelTensor.tensorEquiv (k := k) D B R).symm.injective
  apply coefficientMap_injective D B R hinj
  have hx := RingHom.congr_fun (tensorMap_triangle_inverse (k := k) D B R) x
  have hy := RingHom.congr_fun (tensorMap_triangle_inverse (k := k) D B R) y
  exact hx.trans ((congrArg (AffineKernelPairTensor.tensorEquiv (k := k) D R).symm h).trans hy.symm)

/-- Faithful field tensor reflects the whole kernel-coordinate injection.
Nontrivial R comes from its group counit, not an extra premise. -/
theorem kernelCoordinates_injective [Module.Flat D R] (hinj : Function.Injective (algebraMap B R)) :
    Function.Injective (kernelCoordinates (k := k) D B R) := by
  letI : Nontrivial R := (counit (A := k) R).toRingHom.domain_nontrivial
  have hi : Function.Injective (Algebra.TensorProduct.includeRight :
      KernelRing (k := k) D B →ₐ[k] R ⊗[k] KernelRing (k := k) D B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k R).injective
  intro x y h
  apply hi
  apply kernelTensorMap_injective (k := k) D B R hinj
  change kernelTensorMap (k := k) D B R (1 ⊗ₜ[k] x) =
    kernelTensorMap (k := k) D B R (1 ⊗ₜ[k] y)
  simp only [kernelTensorMap,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,h]

end LocalDensityMass.AffineMixedKernelMaps
