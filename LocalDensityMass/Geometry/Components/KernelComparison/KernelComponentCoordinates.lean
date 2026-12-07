import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisDomain

/-! Residue field projections for same full kernel and U.
Whole geometric coordinate and true base-change squares are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance coordinateFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance coordinateReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance coordinateFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance coordinateFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance coordinateReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance coordinateReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance coordinateReducedInclusionHom : IsMonHom (L.residualReducedKernelInclusion D m hm) :=
  L.residualReducedKernelInclusion_isMonHom D m hm

/-- Entire residue field full-kernel coordinate inclusion. -/
def kernelComponentCoordinates : L.kernelComponentInvariantAlgebra D m hm →ₐ[κ]
    NaiveOrthogonal.globalRing (L.residualKernelObject D m hm) :=
  ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ) _

/-- Entire residue field U coordinate inclusion. -/
def reducedKernelComponentCoordinates : L.reducedKernelComponentInvariantAlgebra D m hm →ₐ[κ]
    NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm) :=
  ComponentGalois.descendedCoordinates (K := AlgebraicClosure κ) _

theorem kernelComponentCoordinates_injective :
    Function.Injective (L.kernelComponentCoordinates D m hm) :=
  ComponentGalois.descendedCoordinates_injective _

theorem reducedKernelComponentCoordinates_injective :
    Function.Injective (L.reducedKernelComponentCoordinates D m hm) :=
  ComponentGalois.descendedCoordinates_injective _

/-- All full-kernel coordinates extend to same geometric coefficients. -/
theorem kernelComponentCoordinates_include
    (f : L.kernelComponentInvariantAlgebra D m hm) :
    Algebra.TensorProduct.includeRight (R := κ) (A := AlgebraicClosure κ)
        (L.kernelComponentCoordinates D m hm f) =
      ComponentGalois.tensorCoordinates (L.residualKernelObject D m hm) f.val :=
  ComponentGalois.descendedCoordinates_include _ f

theorem reducedKernelComponentCoordinates_include
    (f : L.reducedKernelComponentInvariantAlgebra D m hm) :
    Algebra.TensorProduct.includeRight (R := κ) (A := AlgebraicClosure κ)
        (L.reducedKernelComponentCoordinates D m hm f) =
      ComponentGalois.tensorCoordinates (L.residualReducedKernelObject D m hm) f.val :=
  ComponentGalois.descendedCoordinates_include _ f

/-- Residue field scheme projection from same full categorical kernel. -/
def kernelComponentProjection : L.residualKernelObject D m hm ⟶
    L.kernelComponentInvariantScheme D m hm := ComponentGalois.componentProjection _


/-- Whole true source base-change triangle, retaining old geometric model. -/
theorem kernelComponentProjection_geometric :
    L.kernelGeometricComponentProjection D m hm (AlgebraicClosure κ) ≫
        (L.kernelComponentRecoveryIso D m hm).hom =
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
        (L.kernelComponentProjection D m hm) :=
  ComponentGalois.componentProjection_geometric_triangle _

theorem reducedKernelComponentProjection_geometric :
    L.reducedKernelGeometricComponentProjection D m hm (AlgebraicClosure κ) ≫
        (L.reducedKernelComponentRecoveryIso D m hm).hom =
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
        (L.reducedKernelComponentProjection D m hm) :=
  ComponentGalois.componentProjection_geometric_triangle _

/-- Same projections cover all residue field primes. -/
theorem kernelComponentProjection_surjective :
    Surjective (L.kernelComponentProjection D m hm).left :=
  ComponentGalois.componentProjection_surjective _


/-- Faithful flatness is constructed for the entire coordinate algebra. -/
theorem kernelComponentCoordinates_faithfullyFlat :
    letI : Algebra (L.kernelComponentInvariantAlgebra D m hm)
        (NaiveOrthogonal.globalRing (L.residualKernelObject D m hm)) :=
      (L.kernelComponentCoordinates D m hm).toAlgebra
    Module.FaithfullyFlat (L.kernelComponentInvariantAlgebra D m hm)
      (NaiveOrthogonal.globalRing (L.residualKernelObject D m hm)) :=
  ComponentGalois.descendedCoordinates_faithfullyFlat _

theorem reducedKernelComponentCoordinates_faithfullyFlat :
    letI : Algebra (L.reducedKernelComponentInvariantAlgebra D m hm)
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
      (L.reducedKernelComponentCoordinates D m hm).toAlgebra
    Module.FaithfullyFlat (L.reducedKernelComponentInvariantAlgebra D m hm)
      (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
  ComponentGalois.descendedCoordinates_faithfullyFlat _

/-- Exact geometric component fibres of the residue field map. -/
theorem kernelComponentProjection_geometric_fibres
    (x y : (L.kernelComponentFibre D m hm (AlgebraicClosure κ)).left) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.kernelComponentProjection D m hm)).left x =
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
        (L.kernelComponentProjection D m hm)).left y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ComponentGalois.componentProjection_geometric_fibres _ x y

theorem reducedKernelComponentProjection_geometric_fibres
    (x y : (L.reducedKernelComponentFibre D m hm (AlgebraicClosure κ)).left) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.reducedKernelComponentProjection D m hm)).left x =
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
        (L.reducedKernelComponentProjection D m hm)).left y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y :=
  ComponentGalois.componentProjection_geometric_fibres _ x y

end LocalDensityMass.BasedLattice
