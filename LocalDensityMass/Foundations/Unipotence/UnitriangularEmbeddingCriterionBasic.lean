import LocalDensityMass.Foundations.Unipotence.UnitriangularScheme
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupFiberNeighborhood

/-! The closed upper-unitriangular group embedding criterion.
Geometric witnesses are explicit; descent to the base-field criterion
is not asserted by merely renaming this predicate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Milne 14.5(b), stated as a closed group morphism into the represented unitriangular scheme. This definition receives no witness. -/
def HasClosedGroupEmbedding (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] : Prop :=
  ∃ N : ℕ, ∃ f : G ⟶ object k N,
    IsClosedImmersion f.left ∧ (letI := groupObject k N; IsMonHom f)

/-- The geometric version retains the cartesian scalar fibre and its
pulled-back group. It is separate from the base-predicate. -/
def HasGeometricClosedGroupEmbedding
    (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
    (K : Type u) [Field K] [Algebra k K] : Prop :=
  letI : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) :=
    Functor.grpObjObj (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K))
  HasClosedGroupEmbedding ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G)

variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] (N : ℕ)
local instance criterionTargetGroup : GrpObj (object k N) := groupObject k N

/-- Group hom on every scheme test of a constructed subgroup embedding. -/
def embeddingTestPoints (f : G ⟶ object k N) [IsMonHom f]
    (X : Over (NaiveOrthogonal.Base (A := k))) : (X ⟶ G) →* (X ⟶ object k N) where
  toFun p := p ≫ f
  map_one' := MonObj.one_comp _
  map_mul' p q := MonObj.mul_comp p q f

theorem embeddingTestPoints_injective (f : G ⟶ object k N) [IsMonHom f]
    [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k))) :
    Function.Injective (embeddingTestPoints G N f X) := by
  letI : Mono f.left := inferInstance
  letI : Mono f := Over.mono_of_mono_left _
  intro p q hpq
  exact (cancel_mono f).mp hpq
end LocalDensityMass.Unitriangular

