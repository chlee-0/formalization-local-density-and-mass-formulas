import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedImage
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedOrbit
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Finite-type geometry, constructible whole images and rational lifts
for the same scalar-saturated cone and punctured orbits. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance saturatedImageCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedImageCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedImageCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedImageFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedImageFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedImageFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




local instance saturatedImageGLGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0


open RepresentationProjectiveCharts
omit [IsAlgClosed K] in
theorem quotientFieldBorelSaturatedSource_geometry :
    IsAffine (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left ∧
      LocallyOfFiniteType (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom :=
  saturatedSource_geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))

theorem quotientFieldBorelCone_finiteType : LocallyOfFiniteType (L.quotientFieldBorelCone D m hm K).hom :=
  symmetricCone_finiteType (L.quotientFieldBorelLineBasis D m hm K)

theorem quotientFieldBorelSaturatedConeOrbit_finiteType :
    LocallyOfFiniteType (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left :=
  saturatedConeOrbit_finiteType (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)

theorem quotientFieldBorelSaturatedConeOrbit_finitePresentation :
    LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left :=
  saturatedConeOrbit_finitePresentation (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)

theorem quotientFieldBorelSaturatedConeOrbit_constructible :
    IsConstructible (Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left) :=
  saturatedConeOrbit_constructible (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)

theorem quotientFieldBorelSaturatedPuncturedOrbit_finiteType :
    LocallyOfFiniteType (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K).left :=
  saturatedPuncturedOrbit_finiteType (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedPuncturedOrbit_finitePresentation :
    LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K).left :=
  saturatedPuncturedOrbit_finitePresentation (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedPuncturedOrbit_constructible :
    IsConstructible (Set.range (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K).left) :=
  saturatedPuncturedOrbit_constructible (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedPuncturedOrbit_range :
    Set.range (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K).left =
      (L.quotientFieldBorelPuncturedConeInclusion D m hm K).left ⁻¹' Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left :=
  saturatedPuncturedOrbit_range (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedConeOrbit_point_image_iff
    (q : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorelCone D m hm K)) :
    q.left (IsLocalRing.closedPoint K) ∈ Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left ↔
      ∃ (s : AffineEtaleReduction.affine (A := K) K ⟶ Unitriangular.glObject K 1)
        (p : AffineEtaleReduction.affine (A := K) K ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))),
        lift s p ≫ (L.quotientFieldBorelSaturatedConeOrbit D m hm K) = q :=
  saturatedConeOrbit_point_image_iff (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) q

theorem quotientFieldBorelSaturatedPuncturedOrbit_point_image_iff
    (q : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorelPuncturedCone D m hm K)) :
    q.left (IsLocalRing.closedPoint K) ∈ Set.range (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K).left ↔
      ∃ (s : AffineEtaleReduction.affine (A := K) K ⟶ Unitriangular.glObject K 1)
        (p : AffineEtaleReduction.affine (A := K) K ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))),
        lift s p ≫ (L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K) = q :=
  saturatedPuncturedOrbit_point_image_iff (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) q

end LocalDensityMass.BasedLattice
