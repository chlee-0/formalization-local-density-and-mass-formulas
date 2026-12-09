import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelDomainIso
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineExtensionCoordinates
import LocalDensityMass.Geometry.Kernel.SchemeKernel.DescendedKernelCharacterCocycle
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness

/-! Affine relative action and whole original/kernels.
The unit fibre itself supplies the TOP kernel square. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineFirstImageKernel
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B : Type u) [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left]
  [GrpObj (affine (A := k) B)] (q : G ⟶ affine (A := k) B) [IsMonHom q]

def scalarAlgebra : Algebra B (NaiveOrthogonal.globalRing G) := AffineExtensionCoordinates.algebra B q

theorem scalarTower : letI := scalarAlgebra B q
    IsScalarTower k B (NaiveOrthogonal.globalRing G) := AffineExtensionCoordinates.tower B q

def coordinateGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G
attribute [local instance] coordinateGroup

theorem gammaSpec_groups : IsMonHom (ComponentAffine.globalIso G).hom ∧
    IsMonHom (ComponentAffine.globalIso G).inv :=
  ⟨AffineExtensionCoordinates.hom_isMonHom G,AffineExtensionCoordinates.inv_isMonHom G⟩
local instance isoGroup : IsMonHom (ComponentAffine.globalIso G).hom := AffineExtensionCoordinates.hom_isMonHom G

theorem nativeProjection_isMonHom :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    IsMonHom (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G)) := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  exact AffineExtensionCoordinates.projection_isMonHom B q

theorem projection_triangle :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    (ComponentAffine.globalIso G).hom ≫
    AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G) = q := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  exact AffineExtensionCoordinates.projection_triangle B q

def originalKernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
def nativeKernelGroup :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    GrpObj (GroupSchemeKernel.object
    (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G))) := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  exact GroupSchemeKernel.groupObject _
attribute [local instance] originalKernelGroup

/-- The whole kernel iso has no supplied kernel/equivalence premise. -/
def kernelIso :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    GroupSchemeKernel.object q ≅ GroupSchemeKernel.object
    (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G)) := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  exact GroupKernelSourceIso.iso q _ (ComponentAffine.globalIso G) (projection_triangle B q)

theorem kernelIso_groups :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    letI := originalKernelGroup B q
    letI := nativeKernelGroup B q
    IsMonHom (kernelIso B q).hom ∧ IsMonHom (kernelIso B q).inv := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  letI := originalKernelGroup B q
  letI := nativeKernelGroup B q
  exact GroupKernelSourceIso.iso_groups q _ (ComponentAffine.globalIso G) (projection_triangle B q)

theorem kernelIso_triangles :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    (kernelIso B q).hom ≫ GroupSchemeKernel.inclusion _ =
      GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso G).hom ∧
    (kernelIso B q).inv ≫ GroupSchemeKernel.inclusion q =
      GroupSchemeKernel.inclusion _ ≫ (ComponentAffine.globalIso G).inv := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  exact ⟨GroupKernelSourceIso.hom_inclusion q _ (ComponentAffine.globalIso G) (projection_triangle B q),
    GroupKernelSourceIso.inv_inclusion q _ (ComponentAffine.globalIso G) (projection_triangle B q)⟩

theorem kernel_isPullback :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    IsPullback (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso G).hom)
      (toUnit _) (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G))
      η[affine (A := k) B] := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  exact GroupKernelSourceIso.isPullback q _ (ComponentAffine.globalIso G) (projection_triangle B q)

local instance originalKernelAffine : IsAffine (GroupSchemeKernel.object q).left := by
  letI := GroupSchemeKernel.inclusion_closed q
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion q).left
local instance nativeKernelAffine :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    IsAffine (GroupSchemeKernel.object
    (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G))).left := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  letI : IsAffine (affine (A := k) (NaiveOrthogonal.globalRing G)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (NaiveOrthogonal.globalRing G))))
  letI := GroupSchemeKernel.inclusion_closed
    (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G))
  exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion _).left

/-- Both entire canonical Gamma coordinate maps retain their squares. -/
theorem kernel_gamma_squares :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    (ComponentAffine.globalIso (GroupSchemeKernel.object q)).hom ≫
      affineMap (NaiveOrthogonal.globalPullback (kernelIso B q).hom) =
      (kernelIso B q).hom ≫ (ComponentAffine.globalIso _).hom ∧
    (ComponentAffine.globalIso _).hom ≫
      affineMap (NaiveOrthogonal.globalPullback (kernelIso B q).inv) =
      (kernelIso B q).inv ≫ (ComponentAffine.globalIso (GroupSchemeKernel.object q)).hom := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  exact ⟨AffineFieldFlat.coordinate_square _,AffineFieldFlat.coordinate_square _⟩

/-- The inclusion has its group diagrams and closedness. -/
theorem kernel_inclusion_geometry [LocallyOfFiniteType G.hom] :
    IsMonHom (GroupSchemeKernel.inclusion q) ∧ IsClosedImmersion (GroupSchemeKernel.inclusion q).left ∧
      IsAffine (GroupSchemeKernel.object q).left ∧ LocallyOfFiniteType (GroupSchemeKernel.object q).hom :=
  ⟨GroupSchemeKernel.inclusion_isMonHom q,GroupSchemeKernel.inclusion_closed q,
    GroupSchemeKernel.geometry q⟩

theorem module_faithfullyFlat (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat) :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    Module.FaithfullyFlat B (NaiveOrthogonal.globalRing G) := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  exact AffineExtensionCoordinates.faithfullyFlat B q hff

local instance coordinateGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
/-- Same whole fibre and every character supply their normalized t and cocycle. No kernel/scalar/section/cocycle certificate. -/
theorem exists_normalized [IsCommMonObj G]
    (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
    (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object k) [IsMonHom φ] :
    letI := scalarAlgebra B q
    letI := scalarTower B q
    IsCommMonObj (affine (A := k) B) ∧
      ∃ t : affine (A := k) (NaiveOrthogonal.globalRing G) ⟶ AdditiveGroupScheme.object k,
        η[affine (A := k) (NaiveOrthogonal.globalRing G)] ≫ t = η[AdditiveGroupScheme.object k] ∧
        (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso G).hom) ≫ t = φ ∧
        ∃ c : affine (A := k) B ⊗ affine (A := k) B ⟶ AdditiveGroupScheme.object k,
          (AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G) ⊗ₘ
            AffineGaExtensionDescent.projection (k := k) B (NaiveOrthogonal.globalRing G)) ≫ c =
              KernelCharacterMultiplicationDefect.map t ∧ SchemeAdditiveCocycle.Normalized c := by
  letI := scalarAlgebra B q
  letI := scalarTower B q
  letI := nativeProjection_isMonHom B q
  letI : Module.FaithfullyFlat B (NaiveOrthogonal.globalRing G) := module_faithfullyFlat B q hff
  letI : IsCommMonObj (affine (A := k) (NaiveOrthogonal.globalRing G)) :=
    AffineExtensionCoordinates.commutative G
  letI : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
  letI : IsMonHom (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso G).hom) :=
    CategoryTheory.instIsMonHomComp _ _
  exact DescendedKernelCharacterCocycle.exists_normalized B (NaiveOrthogonal.globalRing G)
    (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso G).hom)
    (kernel_isPullback B q) φ
end LocalDensityMass.AffineFirstImageKernel
