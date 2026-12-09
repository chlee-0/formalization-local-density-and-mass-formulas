import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctionReindex
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModelCore

/-! Component group equivalences give split component scheme
isomorphisms, with their categorical group laws and triangle. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GeometricComponentModel
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  (E H : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E] [GrpObj H]
  [IsAffine E.left] [IsAffine H.left] [LocallyOfFiniteType E.hom] [LocallyOfFiniteType H.hom]

/-- Whole finite-function reindexing by the component group equivalence. -/
def labelIso (e : Labels E ≃* Labels H) : target E ≅ target H :=
  ComponentAffine.algebraIso (ComponentSplitField.reindex (K := K) e.toEquiv)

omit [IsAlgClosed K] [IsAffine E.left] [IsAffine H.left]
  [LocallyOfFiniteType E.hom] [LocallyOfFiniteType H.hom] in
/-- Every characteristic coefficient retains its group label. -/
theorem labelIso_point (e : Labels E ≃* Labels H) (c : Labels E) :
    FiniteFunctionGroup.evaluationPoint c ≫ (labelIso E H e).hom =
      FiniteFunctionGroup.evaluationPoint (e c) := by
  apply SemilinearPointFamily.points_ext
  intro f
  change ComponentAffine.fieldPointCoordinates (FiniteFunctionGroup.evaluationPoint c ≫
    AffineEtaleReduction.affineMap (ComponentSplitField.reindex (K := K) e.toEquiv).toAlgHom) f = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose,
    FiniteFunctionGroup.evaluationPoint_coordinates,FiniteFunctionGroup.evaluationPoint_coordinates]
  rfl

omit [IsAlgClosed K] in
/-- The reindexing isomorphism preserves the entire group diagrams. -/
theorem labelIso_isMonHom (e : Labels E ≃* Labels H) : IsMonHom (labelIso E H e).hom := by
  apply FiniteFunctionGroup.isMonHom_of_evaluations
  · rw [FiniteFunctionGroup.extracted_counit_eq]
    apply AlgHom.ext
    intro f
    change f (e 1) = f 1
    rw [map_one]
  · intro c d
    have h : (FiniteFunctionGroup.evaluationPoint c ≫ (labelIso E H e).hom) *
        (FiniteFunctionGroup.evaluationPoint d ≫ (labelIso E H e).hom) =
        FiniteFunctionGroup.evaluationPoint (c*d) ≫ (labelIso E H e).hom := by
      rw [labelIso_point,labelIso_point,labelIso_point,map_mul,FiniteFunctionGroup.evaluationPoint_mul]
    have hc := congrArg ComponentAffine.fieldPointCoordinates h
    simpa only [labelIso,ComponentAffine.algebraIso,ComponentAffine.fieldPointCoordinates_mul,
      ComponentAffine.fieldPointCoordinates_postcompose,FiniteFunctionGroup.evaluationPoint_coordinates] using hc

/-- Class compatibility reflects to the whole triangle. -/
theorem labelIso_triangle (e : Labels E ≃* Labels H) (f : E ⟶ H)
    (he : ∀ p : ComponentPointGroup.Points E,
      e (ComponentPointGroup.projection E p) = ComponentPointGroup.projection H (p ≫ f)) :
    projection E ≫ (labelIso E H e).hom = f ≫ projection H := by
  apply split_scheme_maps_ext E
  intro p
  rw [← Category.assoc,projection_point,labelIso_point,he,← Category.assoc,projection_point]

end LocalDensityMass.GeometricComponentModel
