import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import Mathlib.Algebra.Module.Projective

/-! The whole group kernel pair gives its relative tensor algebra
equivalence and free source-module structure. No flatness, finite generation,
reducedness, image or projectivity certificate is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelPairTensor
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

section Coordinates
variable {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] [Algebra A T]

/-- Both affine inverse morphisms recover an algebra equivalence over
the same base, retaining its whole scalar action. -/
def coordinatesEquiv (e : affine (A := A) S ≅ affine (A := A) T) : S ≃ₐ[A] T where
  __ := coordinates S e.inv
  invFun := coordinates T e.hom
  left_inv x := by
    have h := congrArg (coordinates S) e.hom_inv_id
    conv_lhs at h => rw [← affineMap_coordinates T e.hom]
    rw [coordinates_comp, AffineGroupCoalgebra.coordinates_id] at h
    exact AlgHom.congr_fun h x
  right_inv x := by
    have h := congrArg (coordinates T) e.inv_hom_id
    conv_lhs at h => rw [← affineMap_coordinates S e.inv]
    rw [coordinates_comp, AffineGroupCoalgebra.coordinates_id] at h
    exact AlgHom.congr_fun h x
end Coordinates

variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]

def projection : affine (A := k) R ⟶ affine (A := k) B :=
  affineMap (IsScalarTower.toAlgHom k B R)

variable [IsMonHom (projection (k := k) B R)]
abbrev Kernel := GroupSchemeKernel.object (projection (k := k) B R)
abbrev KernelRing := NaiveOrthogonal.globalRing (Kernel (k := k) B R)

local instance kernelAffine : IsAffine (Kernel (k := k) B R).left := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) B R)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) B R)).left

/-- Both affine pullback squares give the same whole kernel-pair
scheme, including nilpotents, with no faithfully flatness premise. -/
def pairSpecIso : Spec (CommRingCat.of (R ⊗[B] R)) ≅
    (GroupKernelPair.object (projection (k := k) B R)).left := by
  let h := (IsPullback.of_hasPullback (projection (k := k) B R)
    (projection (k := k) B R)).map (Over.forget _)
  let t := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R R)
  exact (h.isoIsPullback _ _ t).symm

theorem pairSpecIso_fst : (pairSpecIso (k := k) B R).hom ≫
    (pullback.fst (projection (k := k) B R) (projection (k := k) B R)).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[B] R)) := by
  exact ((IsPullback.of_hasPullback (projection (k := k) B R)
    (projection (k := k) B R)).map (Over.forget _)).isoIsPullback_inv_fst _ _
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R R))

/-- Gamma-Spec of the whole kernel turns its product square into
the field tensor square. No alternative kernel algebra is supplied. -/
theorem product_square : IsPullback
    (fst (affine (A := k) R) (Kernel (k := k) B R)).left
    ((snd (affine (A := k) R) (Kernel (k := k) B R)).left ≫
      (ComponentAffine.globalIso (Kernel (k := k) B R)).hom.left)
    (affine (A := k) R).hom (affine (A := k) (KernelRing (k := k) B R)).hom := by
  let e := (Over.forget _).mapIso (ComponentAffine.globalIso (Kernel (k := k) B R))
  exact (IsPullback.of_hasPullback (affine (A := k) R).hom (Kernel (k := k) B R).hom).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp only [Iso.refl_hom, Category.id_comp]; rfl) (by simp)
    (by exact (ComponentAffine.globalIso (Kernel (k := k) B R)).hom.w.symm)

def productSpecIso :
    (affine (A := k) R ⊗ Kernel (k := k) B R).left ≅
      Spec (CommRingCat.of (R ⊗[k] KernelRing (k := k) B R)) :=
  (product_square (k := k) B R).isoIsPullback _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct k R (KernelRing (k := k) B R)))

theorem productSpecIso_fst : (productSpecIso (k := k) B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      R →+* R ⊗[k] KernelRing (k := k) B R)) =
      (fst (affine (A := k) R) (Kernel (k := k) B R)).left :=
  (product_square (k := k) B R).isoIsPullback_hom_fst _ _ _

/-- The same group right-difference isomorphism constructs the entire
tensor comparison. No tensor equivalence is an input. -/
def kernelPairSpecIso : Spec (CommRingCat.of (R ⊗[B] R)) ≅
    Spec (CommRingCat.of (R ⊗[k] KernelRing (k := k) B R)) :=
  pairSpecIso (k := k) B R ≪≫
    ((Over.forget _).mapIso (GroupKernelPair.iso (projection (k := k) B R))).symm ≪≫
    productSpecIso (k := k) B R

/-- The first projection is the same R scalar structure, not only
a k-algebra or bare-vector-space comparison. -/
theorem kernelPairSpecIso_fst : (kernelPairSpecIso (k := k) B R).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      R →+* R ⊗[k] KernelRing (k := k) B R)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[B] R)) := by
  have hg : (GroupKernelPair.iso (projection (k := k) B R)).inv.left ≫
      (fst (affine (A := k) R) (Kernel (k := k) B R)).left =
        (pullback.fst (projection (k := k) B R) (projection (k := k) B R)).left :=
    congrArg (fun t => t.left) (GroupKernelPair.fromPair_fst (projection (k := k) B R))
  change ((pairSpecIso (k := k) B R).hom ≫
    (GroupKernelPair.iso (projection (k := k) B R)).inv.left ≫
    (productSpecIso (k := k) B R).hom) ≫ _ = _
  simp only [Category.assoc, productSpecIso_fst, hg, pairSpecIso_fst]

/-- Scheme comparison promoted over same Spec R using its first
projection triangle. -/
def relativeIso : affine (A := R) (R ⊗[B] R) ≅
    affine (A := R) (R ⊗[k] KernelRing (k := k) B R) :=
  Over.isoMk (kernelPairSpecIso (k := k) B R) (kernelPairSpecIso_fst (k := k) B R)

/-- Entire R-algebra equivalence from the whole group kernel pair. -/
def tensorEquiv : R ⊗[B] R ≃ₐ[R] R ⊗[k] KernelRing (k := k) B R :=
  coordinatesEquiv (relativeIso (k := k) B R)

/-- arbitrary-index kernel coordinate basis gives an R-basis of
the same relative tensor. No finite rank or basis certificate is supplied. -/
def tensorBasis : Module.Basis (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R))
    R (R ⊗[B] R) :=
  ((Module.Free.chooseBasis k (KernelRing (k := k) B R)).baseChange R).map
    (tensorEquiv (k := k) B R).toLinearEquiv.symm

include k in
theorem tensor_free : Module.Free R (R ⊗[B] R) :=
  Module.Free.of_basis (tensorBasis (k := k) B R)

include k in
theorem tensor_projective : Module.Projective R (R ⊗[B] R) :=
  Module.Projective.of_basis (tensorBasis (k := k) B R)

end LocalDensityMass.AffineKernelPairTensor
