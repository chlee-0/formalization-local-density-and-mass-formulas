import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineClosedFieldReduction
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisIdentityGeometryCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenSubgroupUnitDimension
import LocalDensityMass.Foundations.Unipotence.ClosedSubgroupSolvableSeries

/-! Same reduced identity component of an entire affine closed-field group.
Closed group inclusion, connected smooth geometry, series and
whole dimension comparison. No whole-group smoothness assumption. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SolvableConnectedComponent
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance reducedGroup : GrpObj (AffineClosedFieldReduction.object G) := AffineClosedFieldReduction.groupObject G
local instance reducedAffine : IsAffine (AffineClosedFieldReduction.object G).left := (AffineClosedFieldReduction.geometry G).1
local instance reducedFinite : LocallyOfFiniteType (AffineClosedFieldReduction.object G).hom := (AffineClosedFieldReduction.geometry G).2.1
local instance reducedReduced : IsReduced (AffineClosedFieldReduction.object G).left := (AffineClosedFieldReduction.geometry G).2.2.1
local instance reducedSmooth : Smooth (AffineClosedFieldReduction.object G).hom := (AffineClosedFieldReduction.geometry G).2.2.2

/-- Identity fibre of the nilradical reduction, over same field. -/
abbrev object := ComponentGalois.identityObject (K := k) (AffineClosedFieldReduction.object G)
def toReduced : object G ⟶ AffineClosedFieldReduction.object G := ComponentGalois.identityInclusion (K := k) _
def inclusion : object G ⟶ G := toReduced G ≫ AffineClosedFieldReduction.inclusion G

def groupObject : GrpObj (object G) := ComponentGalois.identityGroup (K := k) _
local instance ownGroup : GrpObj (object G) := groupObject G
local instance toReducedGroup : IsMonHom (toReduced G) := ComponentGalois.identityInclusion_isMonHom (K := k) _
local instance toReducedOpen : IsOpenImmersion (toReduced G).left := ComponentGalois.identityInclusion_open (K := k) _
local instance toReducedClosed : IsClosedImmersion (toReduced G).left := ComponentGalois.identityInclusion_closed (K := k) _
local instance ownAffine : IsAffine (object G).left := inferInstanceAs (IsAffine (Spec _))

/-- Identity component is connected. No connectedness certificate supplied. -/
theorem connected : ConnectedSpace (object G).left := ComponentGalois.identity_connected (K := k) _

/-- Geometry is confined to the REDUCED identity component. -/
theorem geometry : IsAffine (object G).left ∧ LocallyOfFiniteType (object G).hom ∧
    IsReduced (object G).left ∧ Smooth (object G).hom := by
  refine ⟨inferInstance,?_,isReduced_of_isOpenImmersion (toReduced G).left,?_⟩
  · rw [← (toReduced G).w]
    infer_instance
  · exact ComponentGalois.identity_smooth (K := k) (AffineClosedFieldReduction.object G)

/-- Both group diagrams of the entire composite inclusion. -/
theorem inclusion_isMonHom : IsMonHom (inclusion G) := by
  letI := AffineClosedFieldReduction.inclusion_isMonHom G
  change IsMonHom (toReduced G ≫ AffineClosedFieldReduction.inclusion G)
  infer_instance

theorem inclusion_closed : IsClosedImmersion (inclusion G).left := by
  letI := AffineGroupReduction.inclusion_closed G
  change IsClosedImmersion ((toReduced G).left ≫ (AffineClosedFieldReduction.inclusion G).left)
  infer_instance

theorem inclusion_mono : Mono (inclusion G) := by
  letI := inclusion_closed G
  exact Over.mono_of_mono_left _

/-- Identity inclusion and nilradical homeomorphism preserve
whole dimension, without equidimensionality or smoothness premises. -/
theorem dimension : topologicalKrullDim (object G).left = topologicalKrullDim G.left :=
  (GroupGammaUnitFibre.openSubgroup_dimension (toReduced G)).trans (AffineGroupReduction.dimension G)

/-- Finite closed series restrict through the entire group Mono. -/
theorem series (h : BorelSubgroup.HasSolvableSeries G) : BorelSubgroup.HasSolvableSeries (object G) := by
  letI := inclusion_isMonHom G
  letI := inclusion_mono G
  exact h.of_mono (inclusion G)

variable {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  (j : G ⟶ E) [IsMonHom j] [IsClosedImmersion j.left]
/-- A closed group inclusion yields connected smooth solvable
candidate in same ambient E, with no maximum-dimension premise. -/
def candidate (h : BorelSubgroup.HasSolvableSeries G) : BorelSubgroup.Candidate E := by
  letI := inclusion_isMonHom G
  letI := inclusion_closed G
  exact ⟨object G,groupObject G,inclusion G ≫ j,inferInstance,
    inferInstanceAs (IsClosedImmersion ((inclusion G).left ≫ j.left)),
    (geometry G).1,(geometry G).2.2.2,connected G,series G h⟩

theorem candidate_triangle (h : BorelSubgroup.HasSolvableSeries G) :
    (candidate G j h).inclusion = inclusion G ≫ j := rfl

theorem candidate_dimension (h : BorelSubgroup.HasSolvableSeries G) :
    topologicalKrullDim (candidate G j h).object.left = topologicalKrullDim G.left := dimension G

end LocalDensityMass.SolvableConnectedComponent
