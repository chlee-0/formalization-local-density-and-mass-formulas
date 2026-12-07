import LocalDensityMass.Foundations.Representations.ProjectiveSymmetricAction
import LocalDensityMass.Foundations.FlagVarieties.Families.SymmetricDegrees

/-! True Q_K action on the same scalar dual symmetric algebra.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance borelSymmetricActionCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelSymmetricActionCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelSymmetricActionCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelSymmetricActionFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelSymmetricActionFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelSymmetricActionFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- The same Chevalley representation on every scheme-test scalar symmetric algebra. -/
def quotientFieldBorelSymmetricAction
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :=
  RepresentationProjectiveCharts.symmetricSchemeEquiv
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K) X p

/-- Honest group action from the inverse pullback,over every scheme test. -/
def quotientFieldBorelSymmetricGroupAction
    (X : Over (NaiveOrthogonal.Base (A := K))) :=
  RepresentationProjectiveCharts.symmetricSchemeAction
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K) X

/-- Both inverse equations, with no extra geometry on the receiver. -/
theorem quotientFieldBorelSymmetricAction_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∀ x, (L.quotientFieldBorelSymmetricAction D m hm K X p).symm
      (L.quotientFieldBorelSymmetricAction D m hm K X p x) = x) ∧
    (∀ x, L.quotientFieldBorelSymmetricAction D m hm K X p
      ((L.quotientFieldBorelSymmetricAction D m hm K X p).symm x) = x) :=
  ⟨(L.quotientFieldBorelSymmetricAction D m hm K X p).symm_apply_apply,
    (L.quotientFieldBorelSymmetricAction D m hm K X p).apply_symm_apply⟩

/-- Entire orbit evaluation follows the same matrix and vector. -/
theorem quotientFieldBorelSymmetricAction_orbit
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (RepresentationProjectiveCharts.scalarSymmetricEvaluation
      (L.quotientFieldBorelLineBasis D m hm K)
      (PrimitiveLine.extend (NaiveOrthogonal.globalRing X)
        (L.quotientFieldBorelProjectiveVector D m hm K))).comp
      (L.quotientFieldBorelSymmetricAction D m hm K X p).toAlgHom =
    RepresentationProjectiveCharts.scalarSymmetricEvaluation
      (L.quotientFieldBorelLineBasis D m hm K)
      ((RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) X p).matrix.mulVec
          (PrimitiveLine.extend (NaiveOrthogonal.globalRing X)
            (L.quotientFieldBorelProjectiveVector D m hm K))) :=
  RepresentationProjectiveCharts.symmetricSchemeEquiv_evaluate _ _ _ _ _ _

/-- Every scheme map retains the whole action, not only its field points. -/
theorem quotientFieldBorelSymmetricAction_natural
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y)
    (p : Y ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (RepresentationProjectiveCharts.symmetricScalarMap
      (V := L.quotientFieldBorelLineIndex D m hm K → K)
      (NaiveOrthogonal.globalPullback f)).comp
      ((L.quotientFieldBorelSymmetricAction D m hm K Y p).toAlgHom.restrictScalars K) =
    ((L.quotientFieldBorelSymmetricAction D m hm K X (f ≫ p)).toAlgHom.restrictScalars K).comp
      (RepresentationProjectiveCharts.symmetricScalarMap
        (V := L.quotientFieldBorelLineIndex D m hm K → K)
        (NaiveOrthogonal.globalPullback f)) :=
  RepresentationProjectiveCharts.symmetricSchemeEquiv_natural _ _ _ f p

end LocalDensityMass.BasedLattice
