import LocalDensityMass.Geometry.Components.ComponentSchemes.SolvableConnectedComponent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedOpenSubgroup

/-! Whole regular group maps from connected reduced groups factor through the
same reduced identity component. Existing candidates retain their
object, group and structural map when viewed in that component. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ReducedIdentityFactor
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance reducedGroup : GrpObj (AffineClosedFieldReduction.object G) :=
  AffineClosedFieldReduction.groupObject G
local instance reducedAffine : IsAffine (AffineClosedFieldReduction.object G).left :=
  (AffineClosedFieldReduction.geometry G).1
local instance reducedFinite : LocallyOfFiniteType (AffineClosedFieldReduction.object G).hom :=
  (AffineClosedFieldReduction.geometry G).2.1
local instance reducedInclusionGroup : IsMonHom (AffineClosedFieldReduction.inclusion G) :=
  AffineClosedFieldReduction.inclusion_isMonHom G
local instance reducedInclusionMono : Mono (AffineClosedFieldReduction.inclusion G) :=
  AffineGroupReduction.inclusion_mono G
local instance ownGroup : GrpObj (SolvableConnectedComponent.object G) :=
  SolvableConnectedComponent.groupObject G
local instance toReducedGroup : IsMonHom (SolvableConnectedComponent.toReduced G) :=
  ComponentGalois.identityInclusion_isMonHom (K := k) _
local instance toReducedOpen : IsOpenImmersion (SolvableConnectedComponent.toReduced G).left :=
  ComponentGalois.identityInclusion_open (K := k) _
local instance toReducedClosed : IsClosedImmersion (SolvableConnectedComponent.toReduced G).left :=
  ComponentGalois.identityInclusion_closed (K := k) _
local instance inclusionGroup : IsMonHom (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_isMonHom G
local instance inclusionMono : Mono (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_mono G

variable {X : Over (NaiveOrthogonal.Base (A := k))} [GrpObj X]
  [IsReduced X.left] [ConnectedSpace X.left] (f : X ⟶ G) [IsMonHom f]

/-- Reduction is used only on the reduced source, not arbitrary tests. -/
def toReduced : X ⟶ AffineClosedFieldReduction.object G :=
  AffineClosedFieldReduction.factor G f

theorem toReduced_triangle : toReduced G f ≫ AffineClosedFieldReduction.inclusion G = f :=
  AffineClosedFieldReduction.factor_inclusion G f

theorem toReduced_group : IsMonHom (toReduced G f) :=
  GroupSchemeKernel.factor_isMonHom _ f _ (toReduced_triangle G f)

local instance reducedFactorGroup : IsMonHom (toReduced G f) := toReduced_group G f

/-- The source unit anchors the connected image in the clopen identity component. -/
def factor : X ⟶ SolvableConnectedComponent.object G :=
  ConnectedOpenSubgroup.factor (SolvableConnectedComponent.toReduced G) (toReduced G f)

theorem factor_toReduced : factor G f ≫ SolvableConnectedComponent.toReduced G = toReduced G f :=
  ConnectedOpenSubgroup.factor_triangle _ _

/-- Exact whole ambient triangle. -/
theorem factor_triangle : factor G f ≫ SolvableConnectedComponent.inclusion G = f := by
  change factor G f ≫ (SolvableConnectedComponent.toReduced G ≫
    AffineClosedFieldReduction.inclusion G) = f
  rw [← Category.assoc, factor_toReduced, toReduced_triangle]

theorem factor_group : IsMonHom (factor G f) :=
  ConnectedOpenSubgroup.factor_isMonHom _ _

theorem factor_unique (q : X ⟶ SolvableConnectedComponent.object G)
    (hq : q ≫ SolvableConnectedComponent.inclusion G = f) : q = factor G f := by
  apply (cancel_mono (SolvableConnectedComponent.inclusion G)).mp
  rw [hq, factor_triangle]

theorem factor_exists_unique :
    ∃! q : X ⟶ SolvableConnectedComponent.object G,
      q ≫ SolvableConnectedComponent.inclusion G = f :=
  ⟨factor G f, factor_triangle G f, fun q hq => factor_unique G f q hq⟩

/-- Closedness is inherited from the composite. -/
theorem factor_closed [IsClosedImmersion f.left] : IsClosedImmersion (factor G f).left := by
  letI := SolvableConnectedComponent.inclusion_closed G
  have he : (factor G f).left ≫ (SolvableConnectedComponent.inclusion G).left = f.left :=
    congrArg (fun q => q.left) (factor_triangle G f)
  letI : IsClosedImmersion ((factor G f).left ≫ (SolvableConnectedComponent.inclusion G).left) := by
    rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (factor G f).left (SolvableConnectedComponent.inclusion G).left

theorem factor_mono [IsClosedImmersion f.left] : Mono (factor G f) := by
  letI := factor_closed G f
  exact Over.mono_of_mono_left _

end LocalDensityMass.ReducedIdentityFactor

namespace LocalDensityMass.BorelSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance componentGroup : GrpObj (SolvableConnectedComponent.object G) :=
  SolvableConnectedComponent.groupObject G
local instance componentAffine : IsAffine (SolvableConnectedComponent.object G).left :=
  (SolvableConnectedComponent.geometry G).1
local instance componentFinite : LocallyOfFiniteType (SolvableConnectedComponent.object G).hom :=
  (SolvableConnectedComponent.geometry G).2.1
local instance componentInclusionGroup : IsMonHom (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_isMonHom G
local instance componentInclusionClosed : IsClosedImmersion (SolvableConnectedComponent.inclusion G).left :=
  SolvableConnectedComponent.inclusion_closed G
local instance componentInclusionMono : Mono (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_mono G

variable (B : Candidate G)
local instance candidateReduced : IsReduced B.object.left := by
  letI := integral G B
  infer_instance

/-- Same candidate gets a closed group inclusion in H=(G_red)^0. -/
def candidateToIdentity : B.object ⟶ SolvableConnectedComponent.object G :=
  ReducedIdentityFactor.factor G B.inclusion

theorem candidateToIdentity_triangle :
    candidateToIdentity G B ≫ SolvableConnectedComponent.inclusion G = B.inclusion :=
  ReducedIdentityFactor.factor_triangle G B.inclusion

theorem candidateToIdentity_group : IsMonHom (candidateToIdentity G B) :=
  ReducedIdentityFactor.factor_group G B.inclusion

theorem candidateToIdentity_closed : IsClosedImmersion (candidateToIdentity G B).left :=
  ReducedIdentityFactor.factor_closed G B.inclusion

theorem candidateToIdentity_unique (q : B.object ⟶ SolvableConnectedComponent.object G)
    (hq : q ≫ SolvableConnectedComponent.inclusion G = B.inclusion) :
    q = candidateToIdentity G B := ReducedIdentityFactor.factor_unique G B.inclusion q hq

/-- No new candidate object, group, smoothness or series is chosen. -/
def inIdentity : Candidate (SolvableConnectedComponent.object G) where
  object := B.object
  group := B.group
  inclusion := candidateToIdentity G B
  group_hom := candidateToIdentity_group G B
  closed := candidateToIdentity_closed G B
  affine := B.affine
  smooth := B.smooth
  connected := B.connected
  series := B.series

theorem inIdentity_object : (inIdentity G B).object = B.object := rfl
theorem inIdentity_triangle :
    (inIdentity G B).inclusion ≫ SolvableConnectedComponent.inclusion G = B.inclusion :=
  candidateToIdentity_triangle G B

/-- Conversely, a candidate in H is a candidate in the same ambient. -/
def fromIdentity (C : Candidate (SolvableConnectedComponent.object G)) : Candidate G where
  object := C.object
  group := C.group
  inclusion := C.inclusion ≫ SolvableConnectedComponent.inclusion G
  group_hom := inferInstance
  closed := inferInstanceAs (IsClosedImmersion (C.inclusion.left ≫
    (SolvableConnectedComponent.inclusion G).left))
  affine := C.affine
  smooth := C.smooth
  connected := C.connected
  series := C.series

/-- The same already inclusion-maximal candidate stays maximal in H. -/
theorem inIdentity_maximal (hB : IsMaximal G B) :
    IsMaximal (SolvableConnectedComponent.object G) (inIdentity G B) := by
  intro C f hf
  have ht : f ≫ (fromIdentity G C).inclusion = B.inclusion := by
    change f ≫ (C.inclusion ≫ SolvableConnectedComponent.inclusion G) = B.inclusion
    rw [← Category.assoc, hf, inIdentity_triangle]
  obtain ⟨q, hqg, hq, hqf, hfq⟩ := hB (fromIdentity G C) f ht
  refine ⟨q, hqg, ?_, hqf, hfq⟩
  apply (cancel_mono (SolvableConnectedComponent.inclusion G)).mp
  change (q ≫ candidateToIdentity G B) ≫ SolvableConnectedComponent.inclusion G =
    C.inclusion ≫ SolvableConnectedComponent.inclusion G
  rw [Category.assoc, candidateToIdentity_triangle]
  exact hq

/-- Inclusion-maximality is equivalent in the two ambient groups;
the candidate object itself is unchanged. -/
theorem inIdentity_maximal_iff :
    IsMaximal (SolvableConnectedComponent.object G) (inIdentity G B) ↔ IsMaximal G B := by
  refine ⟨?_, inIdentity_maximal G B⟩
  intro hB M f hf
  have ht : f ≫ (inIdentity G M).inclusion = (inIdentity G B).inclusion := by
    change f ≫ candidateToIdentity G M = candidateToIdentity G B
    apply (cancel_mono (SolvableConnectedComponent.inclusion G)).mp
    rw [Category.assoc, candidateToIdentity_triangle, candidateToIdentity_triangle, hf]
  obtain ⟨q, hqg, hq, hqf, hfq⟩ := hB (inIdentity G M) f ht
  let q' : M.object ⟶ B.object := q
  refine ⟨q', hqg, ?_, hqf, hfq⟩
  have he : q' ≫ candidateToIdentity G B = candidateToIdentity G M := hq
  calc
    q' ≫ B.inclusion = q' ≫ (candidateToIdentity G B ≫ SolvableConnectedComponent.inclusion G) :=
      congrArg (fun z => q' ≫ z) (candidateToIdentity_triangle G B).symm
    _ = (q' ≫ candidateToIdentity G B) ≫ SolvableConnectedComponent.inclusion G :=
      (Category.assoc _ _ _).symm
    _ = candidateToIdentity G M ≫ SolvableConnectedComponent.inclusion G :=
      congrArg (fun z => z ≫ SolvableConnectedComponent.inclusion G) he
    _ = M.inclusion := candidateToIdentity_triangle G M

/-- The still-open maximum-dimension property transfers equivalently, rather
than being inferred from inclusion-maximality. -/
theorem inIdentity_maximum_iff :
    (∀ C : Candidate (SolvableConnectedComponent.object G),
      topologicalKrullDim C.object.left ≤ topologicalKrullDim (inIdentity G B).object.left) ↔
    (∀ C : Candidate G, topologicalKrullDim C.object.left ≤ topologicalKrullDim B.object.left) := by
  constructor
  · intro h C
    exact h (inIdentity G C)
  · intro h C
    exact h (fromIdentity G C)

end LocalDensityMass.BorelSubgroup
