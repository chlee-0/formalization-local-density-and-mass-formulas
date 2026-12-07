import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstPrimitive
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveGaCoordinateInjection
import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance quotientPrimitiveSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance quotientPrimitiveSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

local instance quotientPrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance quotientPrimitiveSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance quotientPrimitiveSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance quotientPrimitiveOwnReducedScheme : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance quotientPrimitiveOwnReducedGamma : _root_.IsReduced
    (centralElementaryGamma G) := inferInstance
local instance quotientPrimitiveOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (centralElementaryGamma G)) := by
  letI := centralElementary_connected G
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

local instance quotientPrimitiveSourceFT : LocallyOfFiniteType
    (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance quotientPrimitiveGaFT : LocallyOfFiniteType (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_finiteType κ
local instance quotientPrimitiveGaSmooth : Smooth (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_smooth κ

variable (r : centralPrimitives G) (hr : r ≠ 0)
local instance quotientPrimitiveMapGroup : IsMonHom (centralPrimitiveMap G r.1) :=
  centralPrimitiveMap_isMonHom G r.1 r.2

include hr

/-- The Ga map has injective whole coefficients, not merely nonzero scalar values. -/
theorem centralPrimitiveMap_coordinates_injective :
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring κ)
      (centralElementaryObject G) (centralPrimitiveMap G r.1)) := by
  rw [centralPrimitiveMap,AffinePrimitiveAdditiveMap.map,
    ComponentAffine.coordinates_spec_comp,AffineRegularFunctionDescent.globalIso_coordinates,AlgHom.id_comp]
  exact PrimitiveGaCoordinateInjection.injective _ r.1
    (centralPrimitive_aeval_injective G r hr)

/-- Nonzero primitive gives a faithfully flat Ga quotient of same E.
Smoothness of this map or reducedness of its whole kernel is not asserted. -/
theorem centralPrimitiveMap_flat_surjective :
    Flat (centralPrimitiveMap G r.1).left ∧
      Surjective (centralPrimitiveMap G r.1).left :=
  InjectiveSmoothTargetGroupFlat.flat_surjective (AdditiveGroupScheme.Ring κ) _
    (centralPrimitiveMap_coordinates_injective G r hr)

theorem centralPrimitiveMap_coordinates_faithfullyFlat :
    (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring κ)
      (centralElementaryObject G)
      (centralPrimitiveMap G r.1)).toRingHom.FaithfullyFlat :=
  InjectiveSmoothTargetGroupFlat.coordinates_faithfullyFlat (AdditiveGroupScheme.Ring κ) _
    (centralPrimitiveMap_coordinates_injective G r hr)

theorem centralPrimitiveMap_gamma_faithfullyFlat :
    (NaiveOrthogonal.globalPullback (centralPrimitiveMap G r.1)).toRingHom.FaithfullyFlat :=
  InjectiveSmoothTargetGroupFlat.gamma_faithfullyFlat (AdditiveGroupScheme.Ring κ) _
    (centralPrimitiveMap_coordinates_injective G r hr)

/-- Every field change keeps the quotient Flat+Surjective. No algebraicity premise. -/
theorem centralPrimitiveMap_field_flat_surjective
    (K : Type u) [Field K] [Algebra κ K] :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (centralPrimitiveMap G r.1)).left ∧
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (centralPrimitiveMap G r.1)).left :=
  ⟨MorphismProperty.overPullbackMap (P := @Flat) _ _
      (centralPrimitiveMap_flat_surjective G r hr).1,
    MorphismProperty.overPullbackMap (P := @Surjective) _ _
      (centralPrimitiveMap_flat_surjective G r hr).2⟩

omit r hr in
/-- The positive branch produces faithfully flat group character,
without a supplied nonzero primitive. Its whole kernel is retained. -/
theorem central_exists_faithfullyFlat_character
    (hG : SchemeLinear.IsUnipotent G) [Smooth G.hom]
    [hconn : ConnectedSpace (geometricCoordinateObject G (AlgebraicClosure κ)).left]
    (hU : 0 < topologicalKrullDim G.left) :
    ∃ s : centralPrimitives G, s ≠ 0 ∧
      IsMonHom (centralPrimitiveMap G s.1) ∧
      Flat (centralPrimitiveMap G s.1).left ∧
      Surjective (centralPrimitiveMap G s.1).left ∧
      (NaiveOrthogonal.globalPullback (centralPrimitiveMap G s.1)).toRingHom.FaithfullyFlat := by
  obtain ⟨s,hs⟩ := centralPrimitives_exists_nonzero G hG (hconn := hconn) hU
  exact ⟨s,hs,centralPrimitiveMap_isMonHom G s.1 s.2,
    (centralPrimitiveMap_flat_surjective G s hs).1,
    (centralPrimitiveMap_flat_surjective G s hs).2,
    centralPrimitiveMap_gamma_faithfullyFlat G s hs⟩

end LocalDensityMass.AffineCenter
