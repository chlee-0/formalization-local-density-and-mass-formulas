import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeCoherence
import LocalDensityMass.Foundations.FlagVarieties.Orbits.PuncturedCone

/-! True Q_K canonical cone action diagrams and unit-rescaling compatibility.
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
local instance borelConeCoherenceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelConeCoherenceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelConeCoherenceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelConeCoherenceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelConeCoherenceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelConeCoherenceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Cone unitor equation. -/
theorem quotientFieldBorelConeAction_unitor :
    (η[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelCone D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K = (λ_ _).hom :=
  RepresentationProjectiveCharts.coneAction_unitor _ _ _

/-- Cone associator equation. -/
theorem quotientFieldBorelConeAction_associator :
    (μ[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelCone D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K =
    (α_ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) _).hom ≫
      (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ◁ L.quotientFieldBorelConeAction D m hm K) ≫
        L.quotientFieldBorelConeAction D m hm K :=
  RepresentationProjectiveCharts.coneAction_associator _ _ _

/-- Punctured-cone unitor equation. -/
theorem quotientFieldBorelPuncturedConeAction_unitor :
    (η[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelPuncturedCone D m hm K) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K = (λ_ _).hom :=
  RepresentationProjectiveCharts.puncturedConeAction_unitor _ _ _

/-- Punctured-cone associator equation. -/
theorem quotientFieldBorelPuncturedConeAction_associator :
    (μ[((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))] ▷ L.quotientFieldBorelPuncturedCone D m hm K) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K =
    (α_ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) _).hom ≫
      (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ◁ L.quotientFieldBorelPuncturedConeAction D m hm K) ≫
        L.quotientFieldBorelPuncturedConeAction D m hm K :=
  RepresentationProjectiveCharts.puncturedConeAction_associator _ _ _

/-- Canonical equivariance of the same open immersion. -/
theorem quotientFieldBorelPuncturedConeInclusion_equivariant :
    L.quotientFieldBorelPuncturedConeAction D m hm K ≫
      L.quotientFieldBorelPuncturedConeInclusion D m hm K =
    (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ◁ L.quotientFieldBorelPuncturedConeInclusion D m hm K) ≫
      L.quotientFieldBorelConeAction D m hm K :=
  RepresentationProjectiveCharts.puncturedConeInclusion_equivariant _ _ _

/-- Receiving-unit rescaling on the same punctured cone. -/
def quotientFieldBorelPuncturedConeRescale
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (a : (NaiveOrthogonal.globalRing X)ˣ)
    (q : X ⟶ L.quotientFieldBorelPuncturedCone D m hm K) :=
  RepresentationProjectiveCharts.puncturedConeRescale
    (L.quotientFieldBorelLineBasis D m hm K) a q

/-- Every scheme map retains the receiving-unit rescaling. -/
theorem quotientFieldBorelPuncturedConeRescale_natural
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y)
    (a : (NaiveOrthogonal.globalRing Y)ˣ)
    (q : Y ⟶ L.quotientFieldBorelPuncturedCone D m hm K) :
    f ≫ L.quotientFieldBorelPuncturedConeRescale D m hm K Y a q =
      L.quotientFieldBorelPuncturedConeRescale D m hm K X
        (Units.map (NaiveOrthogonal.globalPullback f).toRingHom.toMonoidHom a) (f ≫ q) :=
  RepresentationProjectiveCharts.puncturedConeRescale_precompose _ f a q

/-- Receiving-unit rescaling commutes with the whole regular action. -/
theorem quotientFieldBorelPuncturedConeAction_rescale
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (a : (NaiveOrthogonal.globalRing X)ˣ)
    (q : X ⟶ L.quotientFieldBorelPuncturedCone D m hm K) :
    lift p (L.quotientFieldBorelPuncturedConeRescale D m hm K X a q) ≫
      L.quotientFieldBorelPuncturedConeAction D m hm K =
    L.quotientFieldBorelPuncturedConeRescale D m hm K X a
      (lift p q ≫ L.quotientFieldBorelPuncturedConeAction D m hm K) :=
  RepresentationProjectiveCharts.puncturedConeAction_rescale _ _ _ p a q

/-- Explicit all-scheme naturality for the same honest inverse-function action. -/
theorem quotientFieldBorelSymmetricGroupAction_natural
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y) (p : Y ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    (RepresentationProjectiveCharts.symmetricScalarMap
      (V := L.quotientFieldBorelLineIndex D m hm K → K)
      (NaiveOrthogonal.globalPullback f)).comp
        ((L.quotientFieldBorelSymmetricGroupAction D m hm K Y p).toAlgHom.restrictScalars K) =
    ((L.quotientFieldBorelSymmetricGroupAction D m hm K X (f ≫ p)).toAlgHom.restrictScalars K).comp
      (RepresentationProjectiveCharts.symmetricScalarMap
        (V := L.quotientFieldBorelLineIndex D m hm K → K) (NaiveOrthogonal.globalPullback f)) :=
  RepresentationProjectiveCharts.symmetricSchemeAction_natural _ _ _ f p

/-- Exact old primitive orbit class of the same restricted orbit. -/
theorem quotientFieldBorelPuncturedConeOrbit_primitiveClass
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    PrimitiveProjective.point (RepresentationProjectiveCharts.coneCoordinates
      (L.quotientFieldBorelLineBasis D m hm K)
      ((p ≫ L.quotientFieldBorelPuncturedConeOrbit D m hm K) ≫
        L.quotientFieldBorelPuncturedConeInclusion D m hm K))
      (RepresentationProjectiveCharts.puncturedConeOrbit_primitive
        (L.quotientFieldBorelLineBasis D m hm K) _
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K)
        (L.quotientFieldBorelProjectiveVector_primitive D m hm K) X p) =
      L.quotientFieldBorelProjectiveOrbit D m hm K X p :=
  RepresentationProjectiveCharts.puncturedConeOrbit_primitiveClass _ _ _ _ _ X p

end LocalDensityMass.BasedLattice
