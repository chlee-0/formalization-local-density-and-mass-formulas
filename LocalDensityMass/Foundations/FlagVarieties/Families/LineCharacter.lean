import LocalDensityMass.Foundations.Representations.ProjectiveLineCharacter
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartOpen
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeNormalization

/-! Same Borel line character and whole right-translation compatibility.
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
local instance borelCharacterCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelCharacterCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelCharacterCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelCharacterFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelCharacterFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelCharacterFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




local instance borelCharacterGLGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0

/-- Same Borel lifts supply line preservation internally on every scheme. -/
theorem quotientFieldBorelLine_preserved
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) X
          (h ≫ (L.quotientFieldBorel D m hm K).inclusion)).matrix.mulVec
        (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) =
        c • PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K) := by
  have he := (L.quotientFieldBorelLine_stabilizer_allScheme D m hm K X
    (h ≫ (L.quotientFieldBorel D m hm K).inclusion)).mpr
      ⟨h,rfl,fun q hq => Over.OverMorphism.ext
        ((cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
          (congrArg (fun f => f.left) hq))⟩
  simpa only [RepresentationOrbit.arrays,L.quotientFieldBorelProjectiveVector_scalar D m hm K] using he

/-- Receiving unit character, retaining both inverse arrays. -/
def quotientFieldBorelLineUnit
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    (NaiveOrthogonal.globalRing X)ˣ :=
  RepresentationProjectiveCharts.lineUnit _ _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorel D m hm K).inclusion
    (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelLine_preserved D m hm K) h

/-- Regular character from same chosen Borel to EXISTING GL1. -/
def quotientFieldBorelLineCharacter :
    (L.quotientFieldBorel D m hm K).object ⟶ Unitriangular.glObject K 1 :=
  RepresentationProjectiveCharts.lineCharacter _ _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorel D m hm K).inclusion
    (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelLine_preserved D m hm K)

/-- Group-morphism property. No character certificate supplied. -/
theorem quotientFieldBorelLineCharacter_isMonHom :
    IsMonHom (L.quotientFieldBorelLineCharacter D m hm K) :=
  RepresentationProjectiveCharts.lineCharacter_isMonHom _ _ _ _ _ _ _ _

/-- Every scheme sees exactly the derived global unit. -/
theorem quotientFieldBorelLineCharacter_on_tests
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    RepresentationProjectiveCharts.scalarUnitEquiv X
      (h ≫ L.quotientFieldBorelLineCharacter D m hm K) =
        L.quotientFieldBorelLineUnit D m hm K h :=
  RepresentationProjectiveCharts.lineCharacter_on_tests _ _ _ _ _ _ _ _ h

/-- The whole same cone orbit right-translates by the Borel unit character. -/
theorem quotientFieldBorelConeOrbit_right
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    (p*(h ≫ (L.quotientFieldBorel D m hm K).inclusion)) ≫
      L.quotientFieldBorelConeOrbit D m hm K =
    RepresentationProjectiveCharts.coneRescale (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineUnit D m hm K h).val
      (p ≫ L.quotientFieldBorelConeOrbit D m hm K) :=
  RepresentationProjectiveCharts.coneOrbit_right _ _ _ _ _ _ _ _ p h

/-- The universal-product diagram, not merely rational point invariance. -/
theorem quotientFieldBorelConeOrbit_right_diagram :
    RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion ≫
      L.quotientFieldBorelConeOrbit D m hm K =
    lift (snd _ _ ≫ L.quotientFieldBorelLineCharacter D m hm K)
      (fst _ _ ≫ L.quotientFieldBorelConeOrbit D m hm K) ≫
        RepresentationProjectiveCharts.regularScalarConeAction (L.quotientFieldBorelLineBasis D m hm K) :=
  RepresentationProjectiveCharts.coneOrbit_right_diagram _ _ _ _ _ _ _ _

/-- Whole normalized chart values are invariant under same Borel right translation. -/
theorem quotientFieldBorelConeOrbit_right_normalize
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object)
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (hi : IsUnit (RepresentationProjectiveCharts.coneCoordinates
      (L.quotientFieldBorelLineBasis D m hm K)
      (p ≫ L.quotientFieldBorelConeOrbit D m hm K) i)) :
    RepresentationProjectiveCharts.normalizeCone (L.quotientFieldBorelLineBasis D m hm K)
      ((p*(h ≫ (L.quotientFieldBorel D m hm K).inclusion)) ≫
        L.quotientFieldBorelConeOrbit D m hm K) i
      (by rw [L.quotientFieldBorelConeOrbit_right D m hm K,
            RepresentationProjectiveCharts.coneRescale_coordinates]
          exact (L.quotientFieldBorelLineUnit D m hm K h).isUnit.mul hi) =
    RepresentationProjectiveCharts.normalizeCone (L.quotientFieldBorelLineBasis D m hm K)
      (p ≫ L.quotientFieldBorelConeOrbit D m hm K) i hi :=
  RepresentationProjectiveCharts.coneOrbit_right_normalize _ _ _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelLine_preserved D m hm K) p h i hi


/-- Regular right translation restricts to the same D(a_i). -/
def quotientFieldBorelSourceRightAction
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateSource D m hm K i ⊗
      (L.quotientFieldBorel D m hm K).object ⟶
        L.quotientFieldBorelCoordinateSource D m hm K i :=
  RepresentationProjectiveCharts.orbitSourceRightAction _ _ _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelLine_preserved D m hm K) i

/-- Whole old chart, with exact regular Borel invariance. -/
theorem quotientFieldBorelSourceRightAction_old_chart
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelSourceRightAction D m hm K i).left ≫
      L.quotientFieldBorelOpenChartMorphism D m hm K i =
    (fst (L.quotientFieldBorelCoordinateSource D m hm K i)
      (L.quotientFieldBorel D m hm K).object).left ≫
        L.quotientFieldBorelOpenChartMorphism D m hm K i :=
  RepresentationProjectiveCharts.orbitSourceRightAction_old_chart _ _ _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelLine_preserved D m hm K) i

end LocalDensityMass.BasedLattice
