import LocalDensityMass.Foundations.GroupSchemes.ProjectivePuncturedCone
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeAction
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartOpen

/-! True Q_K regular action on the same punctured cone.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance borelPuncturedConeCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelPuncturedConeCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelPuncturedConeCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelPuncturedConeFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelPuncturedConeFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelPuncturedConeFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Open subscheme of the same Chevalley symmetric cone. -/
abbrev quotientFieldBorelPuncturedCone :=
  RepresentationProjectiveCharts.puncturedCone (L.quotientFieldBorelLineBasis D m hm K)

def quotientFieldBorelPuncturedConeInclusion :
    L.quotientFieldBorelPuncturedCone D m hm K ⟶ L.quotientFieldBorelCone D m hm K :=
  RepresentationProjectiveCharts.puncturedConeInclusion _

/-- The regular action restricts without a new action certificate. -/
def quotientFieldBorelPuncturedConeAction :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) ⊗
        L.quotientFieldBorelPuncturedCone D m hm K ⟶
          L.quotientFieldBorelPuncturedCone D m hm K :=
  RepresentationProjectiveCharts.puncturedConeAction _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)

/-- Entire action triangle into the same cone. -/
theorem quotientFieldBorelPuncturedConeAction_triangle :
    L.quotientFieldBorelPuncturedConeAction D m hm K ≫
      L.quotientFieldBorelPuncturedConeInclusion D m hm K =
    lift (fst _ _) (snd _ _ ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K :=
  RepresentationProjectiveCharts.puncturedConeAction_triangle _ _ _

/-- Unit diagram on the open. -/
theorem quotientFieldBorelPuncturedConeAction_unit :
    lift (1 : L.quotientFieldBorelPuncturedCone D m hm K ⟶ _) (𝟙 _) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K = 𝟙 _ :=
  RepresentationProjectiveCharts.puncturedConeAction_unit _ _ _

/-- Associativity on every scheme test, with no affine-test premise. -/
theorem quotientFieldBorelPuncturedConeAction_associative
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p s : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (q : X ⟶ L.quotientFieldBorelPuncturedCone D m hm K) :
    lift (p*s) q ≫ L.quotientFieldBorelPuncturedConeAction D m hm K =
      lift p (lift s q ≫ L.quotientFieldBorelPuncturedConeAction D m hm K) ≫
        L.quotientFieldBorelPuncturedConeAction D m hm K :=
  RepresentationProjectiveCharts.puncturedConeAction_associative _ _ _ p s q

/-- Both inverse-action equations on the whole open. -/
theorem quotientFieldBorelPuncturedConeAction_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (q : X ⟶ L.quotientFieldBorelPuncturedCone D m hm K) :
    (lift p (lift p⁻¹ q ≫ L.quotientFieldBorelPuncturedConeAction D m hm K) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K = q) ∧
    (lift p⁻¹ (lift p q ≫ L.quotientFieldBorelPuncturedConeAction D m hm K) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K = q) :=
  RepresentationProjectiveCharts.puncturedConeAction_inverse _ _ _ p q

/-- Same primitive vector derives the restricted orbit internally. -/
def quotientFieldBorelPuncturedConeOrbit :=
  RepresentationProjectiveCharts.puncturedConeOrbit
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

/-- Every orbit numerator and the whole old morphism survive the open restriction. -/
theorem quotientFieldBorelPuncturedConeOrbit_triangle :
    L.quotientFieldBorelPuncturedConeOrbit D m hm K ≫
      L.quotientFieldBorelPuncturedConeInclusion D m hm K =
        L.quotientFieldBorelConeOrbit D m hm K :=
  RepresentationProjectiveCharts.puncturedConeOrbit_triangle _ _ _ _ _

/-- Restricted orbit recovers EXACTLY every same old coefficient neighborhood. -/
theorem quotientFieldBorelPuncturedConeOrbit_preimage_coordinate
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPuncturedConeOrbit D m hm K).left ⁻¹ᵁ
      RepresentationProjectiveCharts.puncturedConeCoordinateOpen
        (L.quotientFieldBorelLineBasis D m hm K) i =
      L.quotientFieldBorelChartOpen D m hm K i :=
  RepresentationProjectiveCharts.puncturedConeOrbit_preimage_coordinate _ _ _ _ _ i

end LocalDensityMass.BasedLattice
