import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupMixedKernelPair
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelPairTensor

/-! The mixed group kernel pair gives its entire R-algebra tensor
comparison. No flatness,image,basis or tensor-equivalence certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineMixedKernelTensor
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (D B R : Type u) [CommRing D] [CommRing B] [CommRing R]
  [Algebra k D] [Algebra k B] [Algebra k R] [Algebra D B] [Algebra D R] [Algebra B R]
  [IsScalarTower k D B] [IsScalarTower k D R] [IsScalarTower k B R] [IsScalarTower D B R]
  [GrpObj (affine (A := k) D)] [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)] [IsMonHom (projection (k := k) D B)]

theorem composite_eq : projection (k := k) B R ≫ projection (k := k) D B = projection (k := k) D R := by
  unfold projection
  rw [← affineMap_comp]
  congr 1
  ext d
  exact (IsScalarTower.algebraMap_apply D B R d).symm

abbrev Kernel := GroupSchemeKernel.object (projection (k := k) D B)
abbrev KernelRing := NaiveOrthogonal.globalRing (Kernel (k := k) D B)
local instance kernelAffine : IsAffine (Kernel (k := k) D B).left := by
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) D B)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) D B)).left

/-- The mixed pullback retains both scalar maps. -/
theorem pair_square : IsPullback
    (pullback.fst (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left
    (pullback.snd (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left
    (projection (k := k) D R).left (projection (k := k) D B).left := by
  have h := (IsPullback.of_hasPullback (projection (k := k) B R ≫ projection (k := k) D B)
    (projection (k := k) D B)).map (Over.forget _)
  change IsPullback
    (pullback.fst (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left
    (pullback.snd (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left
    (projection (k := k) B R ≫ projection (k := k) D B).left (projection (k := k) D B).left at h
  have he := congrArg (fun f => f.left) (composite_eq (k := k) D B R)
  rw [he] at h
  exact h

def pairSpecIso : Spec (CommRingCat.of (R ⊗[D] B)) ≅
    (GroupMixedKernelPair.object (projection (k := k) B R) (projection (k := k) D B)).left :=
  ((pair_square (k := k) D B R).isoIsPullback _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D R B))).symm

theorem pairSpecIso_fst : (pairSpecIso (k := k) D B R).hom ≫
    (pullback.fst (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[D] B)) :=
  (pair_square (k := k) D B R).isoIsPullback_inv_fst _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D R B))

/-- Gamma-Spec of the same whole kernel, without reducing it. -/
theorem product_square : IsPullback
    (fst (affine (A := k) R) (Kernel (k := k) D B)).left
    ((snd (affine (A := k) R) (Kernel (k := k) D B)).left ≫
      (ComponentAffine.globalIso (Kernel (k := k) D B)).hom.left)
    (affine (A := k) R).hom (affine (A := k) (KernelRing (k := k) D B)).hom := by
  let e := (Over.forget _).mapIso (ComponentAffine.globalIso (Kernel (k := k) D B))
  exact (IsPullback.of_hasPullback (affine (A := k) R).hom (Kernel (k := k) D B).hom).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp only [Iso.refl_hom,Category.id_comp];rfl) (by simp)
    (by exact (ComponentAffine.globalIso (Kernel (k := k) D B)).hom.w.symm)

def productSpecIso : (affine (A := k) R ⊗ Kernel (k := k) D B).left ≅
    Spec (CommRingCat.of (R ⊗[k] KernelRing (k := k) D B)) :=
  (product_square (k := k) D B R).isoIsPullback _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k R (KernelRing (k := k) D B)))

theorem productSpecIso_fst : (productSpecIso (k := k) D B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] KernelRing (k := k) D B)) =
      (fst (affine (A := k) R) (Kernel (k := k) D B)).left :=
  (product_square (k := k) D B R).isoIsPullback_hom_fst _ _ _

def mixedSpecIso : Spec (CommRingCat.of (R ⊗[D] B)) ≅
    Spec (CommRingCat.of (R ⊗[k] KernelRing (k := k) D B)) :=
  pairSpecIso (k := k) D B R ≪≫
    ((Over.forget _).mapIso (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B))).symm ≪≫
    productSpecIso (k := k) D B R

theorem mixedSpecIso_fst : (mixedSpecIso (k := k) D B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] KernelRing (k := k) D B)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[D] B)) := by
  have hg : (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv.left ≫
      (fst (affine (A := k) R) (Kernel (k := k) D B)).left =
        (pullback.fst (projection (k := k) B R ≫ projection (k := k) D B) (projection (k := k) D B)).left :=
    congrArg (fun f => f.left)
      (GroupMixedKernelPair.fromPair_fst (projection (k := k) B R) (projection (k := k) D B))
  change ((pairSpecIso (k := k) D B R).hom ≫
    (GroupMixedKernelPair.iso (projection (k := k) B R) (projection (k := k) D B)).inv.left ≫
    (productSpecIso (k := k) D B R).hom) ≫ _ = _
  simp only [Category.assoc,productSpecIso_fst,hg,pairSpecIso_fst]

def relativeIso : affine (A := R) (R ⊗[D] B) ≅ affine (A := R) (R ⊗[k] KernelRing (k := k) D B) :=
  Over.isoMk (mixedSpecIso (k := k) D B R) (mixedSpecIso_fst (k := k) D B R)

/-- Entire R-algebra comparison, not a bare k-linear equivalence. -/
def tensorEquiv : R ⊗[D] B ≃ₐ[R] R ⊗[k] KernelRing (k := k) D B :=
  AffineKernelPairTensor.coordinatesEquiv (relativeIso (k := k) D B R)

end LocalDensityMass.AffineMixedKernelTensor
