import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineMixedKernelMaps
import LocalDensityMass.Foundations.Unipotence.AffineNilpotentImageFree
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness

/-! The same whole-kernel map, with Gamma-Spec group,
scalar tower and counit comparisons,feeds the nilpotent case. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineNilpotentKernelMap
open AffineEtaleReduction AffineKernelPairTensor AffineMixedKernelMaps
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (D B R : Type u) [CommRing D] [CommRing B] [CommRing R]
  [Algebra k D] [Algebra k B] [Algebra k R] [Algebra D B] [algebraDR : Algebra D R] [Algebra B R]
  [IsScalarTower k D B] [towerkDR : IsScalarTower k D R] [IsScalarTower k B R] [towerDBR : IsScalarTower D B R]
  [GrpObj (affine (A := k) D)] [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)] [IsMonHom (projection (k := k) D B)]
  [IsMonHom (projection (k := k) D R)]

local instance kernelAffine : IsAffine (Kernel (k := k) D R).left := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) D R)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) D R)).left
local instance targetKernelAffine : IsAffine (Kernel (k := k) D B).left := by
  letI : IsAffine (affine (A := k) B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI := GroupSchemeKernel.inclusion_closed (projection (k := k) D B)
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion (projection (k := k) D B)).left

def kernelGroup : GrpObj (Kernel (k := k) D R) :=
  GroupSchemeKernel.groupObject (projection (k := k) D R)
def targetKernelGroup : GrpObj (Kernel (k := k) D B) :=
  GroupSchemeKernel.groupObject (projection (k := k) D B)
attribute [local instance] kernelGroup targetKernelGroup

def nilpotentCoordinateGroup : GrpObj (affine (A := k) (KernelRing (k := k) D R)) :=
  AffineFieldFlat.coordinateGroup (Kernel (k := k) D R)
def targetCoordinateGroup : GrpObj (affine (A := k) (KernelRing (k := k) D B)) :=
  AffineFieldFlat.coordinateGroup (Kernel (k := k) D B)
attribute [local instance] nilpotentCoordinateGroup targetCoordinateGroup

/-- Both Gamma-Spec directions preserve group, for both whole kernels. -/
theorem gammaSpec_groups :
    IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D R)).hom ∧
    IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D R)).inv ∧
    IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D B)).hom ∧
    IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D B)).inv := by
  letI : IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D R)).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso (Kernel (k := k) D B)).hom := CategoryTheory.isMonHom_ofIso _
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- The coordinate map is the entire canonical global pullback. -/
theorem coordinates_eq_globalPullback : kernelCoordinates (k := k) D B R =
    NaiveOrthogonal.globalPullback (kernelMap (k := k) D B R) := by
  apply (AffineEtaleReduction.coordinatesEquiv (KernelRing (k := k) D B)).symm.injective
  change affineMap (kernelCoordinates (k := k) D B R) =
    affineMap (NaiveOrthogonal.globalPullback (kernelMap (k := k) D B R))
  rw [kernelCoordinates,affineMap_coordinates,AffineFieldFlat.coordinate_expression]

theorem coordinate_isMonHom : IsMonHom (affineMap (kernelCoordinates (k := k) D B R)) := by
  letI : IsMonHom (kernelMap (k := k) D B R) := kernelMap_isMonHom (k := k) D B R
  rw [coordinates_eq_globalPullback]
  exact AffineFieldFlat.coordinate_isMonHom _

/-- Whole counits compare through the same coordinate map. -/
theorem coordinate_counit :
    (counit (A := k) (KernelRing (k := k) D R)).comp (kernelCoordinates (k := k) D B R) =
      counit (A := k) (KernelRing (k := k) D B) := by
  letI := coordinate_isMonHom (k := k) D B R
  apply (AffineEtaleReduction.coordinatesEquiv (KernelRing (k := k) D B)).symm.injective
  simp only [AffineEtaleReduction.coordinatesEquiv,Equiv.coe_fn_symm_mk,affineMap_comp]
  simp only [counit,affineMap_coordinates]
  exact MonObj.one_comp _

/-- Kernel-coordinate scalar action, no supplied algebra/tower. -/
def scalarAlgebra : Algebra (KernelRing (k := k) D B) (KernelRing (k := k) D R) :=
  (kernelCoordinates (k := k) D B R).toAlgebra
attribute [local instance] scalarAlgebra

theorem scalarTower : IsScalarTower k (KernelRing (k := k) D B) (KernelRing (k := k) D R) :=
  IsScalarTower.of_algHom (kernelCoordinates (k := k) D B R)
attribute [local instance] scalarTower

theorem nativeProjection_eq : projection (k := k) (KernelRing (k := k) D B) (KernelRing (k := k) D R) =
    affineMap (kernelCoordinates (k := k) D B R) := by
  unfold projection
  congr 1

theorem nativeProjection_isMonHom :
    IsMonHom (projection (k := k) (KernelRing (k := k) D B) (KernelRing (k := k) D R)) := by
  rw [nativeProjection_eq]
  exact coordinate_isMonHom (k := k) D B R
attribute [local instance] nativeProjection_isMonHom

/-- Nilpotent target augmentation plus whole-kernel injection
construct freeness/FF. No nilpotence claim for the kernel. -/
theorem free_faithfullyFlat [Module.Flat D R] (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : AffineKernelCoordinates.augmentation (k := k) (KernelRing (k := k) D B) ^ n = ⊥) :
    Module.Free (KernelRing (k := k) D B) (KernelRing (k := k) D R) ∧
    Module.FaithfullyFlat (KernelRing (k := k) D B) (KernelRing (k := k) D R) := by
  exact AffineKernelCoordinates.free_faithfullyFlat_of_nilpotent (k := k)
    (KernelRing (k := k) D B) (KernelRing (k := k) D R)
    (kernelCoordinates_injective (k := k) D B R hi) hn

theorem coordinate_faithfullyFlat [Module.Flat D R] (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : AffineKernelCoordinates.augmentation (k := k) (KernelRing (k := k) D B) ^ n = ⊥) :
    (kernelCoordinates (k := k) D B R).toRingHom.FaithfullyFlat := by
  change (algebraMap (KernelRing (k := k) D B) (KernelRing (k := k) D R)).FaithfullyFlat
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr (free_faithfullyFlat (k := k) D B R hi hn).2

theorem kernelMap_flat_surjective [Module.Flat D R] (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : AffineKernelCoordinates.augmentation (k := k) (KernelRing (k := k) D B) ^ n = ⊥) :
    Flat (kernelMap (k := k) D B R).left ∧ Surjective (kernelMap (k := k) D B R).left := by
  have hc : Flat (affineMap (kernelCoordinates (k := k) D B R)).left ∧
      Surjective (affineMap (kernelCoordinates (k := k) D B R)).left :=
    (flat_and_surjective_SpecMap_iff _).mpr (coordinate_faithfullyFlat (k := k) D B R hi hn)
  letI := hc.1
  letI := hc.2
  have he : kernelMap (k := k) D B R =
      (ComponentAffine.globalIso (Kernel (k := k) D R)).hom ≫
        affineMap (kernelCoordinates (k := k) D B R) ≫
          (ComponentAffine.globalIso (Kernel (k := k) D B)).inv := by
    rw [coordinates_eq_globalPullback,AffineFieldFlat.coordinate_expression]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  rw [he]
  change Flat (_ ≫ _ ≫ _) ∧ Surjective (_ ≫ _ ≫ _)
  exact ⟨inferInstance,inferInstance⟩

theorem kernelMap_gamma_faithfullyFlat [Module.Flat D R] (hi : Function.Injective (algebraMap B R)) {n : ℕ}
    (hn : AffineKernelCoordinates.augmentation (k := k) (KernelRing (k := k) D B) ^ n = ⊥) :
    (NaiveOrthogonal.globalPullback (kernelMap (k := k) D B R)).toRingHom.FaithfullyFlat := by
  rw [← coordinates_eq_globalPullback]
  exact coordinate_faithfullyFlat (k := k) D B R hi hn

end LocalDensityMass.AffineNilpotentKernelMap
