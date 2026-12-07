import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedImage
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleSurjectivity

/-! Openness of a constructible homogeneous image. No target group or
irreducibility is assumed. Geometric inputs remain explicit in the criterion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.ConstructibleInterior
variable {X : Type*} [TopologicalSpace X]

/-- Finite unions of closed sets with empty interior still have empty interior. -/
theorem closed_union_empty {s t : Set X} (hs : IsClosed s)
    (hi : interior s = ∅) (hj : interior t = ∅) : interior (s ∪ t) = ∅ := by
  rw [interior_union_isClosed_of_interior_empty hs hj,hi]

theorem frontier_union_empty {s t : Set X}
    (hs : interior (frontier s) = ∅) (ht : interior (frontier t) = ∅) :
    interior (frontier (s ∪ t)) = ∅ := by
  have h : frontier (s ∪ t) ⊆ frontier s ∪ frontier t :=
    (frontier_union_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)
  exact Set.eq_empty_of_subset_empty ((interior_mono h).trans_eq
    (closed_union_empty isClosed_frontier hs ht))

theorem frontier_inter_empty {s t : Set X}
    (hs : interior (frontier s) = ∅) (ht : interior (frontier t) = ∅) :
    interior (frontier (s ∩ t)) = ∅ := by
  have h : frontier (s ∩ t) ⊆ frontier s ∪ frontier t :=
    (frontier_inter_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)
  exact Set.eq_empty_of_subset_empty ((interior_mono h).trans_eq
    (closed_union_empty isClosed_frontier hs ht))

theorem open_frontier_empty {s : Set X} (hs : IsOpen s) : interior (frontier s) = ∅ := by
  rw [← frontier_compl s]
  exact interior_frontier hs.isClosed_compl

/-- A finite constructible Boolean combination has no open subset in its frontier. -/
theorem frontier_empty (s : Set X) (hs : IsConstructible s) : interior (frontier s) = ∅ := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht => ⟨hs.1.union ht.1,hs.2.union ht.2⟩,
      fun s hs t ht => ⟨hs.1.inter ht.1,hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => simp
  | top_mem => simp
  | sdiff U hU V hV =>
    change interior (frontier (U ∩ Vᶜ)) = ∅
    apply frontier_inter_empty (open_frontier_empty hU.1)
    rw [frontier_compl]
    exact open_frontier_empty hV.1
  | sup s hs t ht ihs iht => exact frontier_union_empty ihs iht

/-- Dense constructible sets have an nonempty open, without irreducibility. -/
theorem exists_open [Nonempty X] (s : Set X) (hs : IsConstructible s) (hd : Dense s) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ s := by
  refine ⟨interior s,isOpen_interior,?_,interior_subset⟩
  by_contra he
  have h := frontier_empty s hs
  rw [frontier,hd.closure_eq,Set.not_nonempty_iff_eq_empty.mp he,
    Set.sdiff_empty,interior_univ] at h
  exact Set.univ_nonempty.ne_empty h
end LocalDensityMass.ConstructibleInterior

namespace LocalDensityMass.ConstructibleOrbitOpen
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  {G Y : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsAffine Y.left]
  (f : G ⟶ Y)
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- A rational point in the image lifts as a whole morphism into G. -/
theorem point_lift (p : P ⟶ Y)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ Set.range f.left) :
    ∃ q : P ⟶ G, q ≫ f = p := by
  let e := ConnectedOpenGroupImage.baseIso (k := K)
  have hp' : (e.hom ≫ p).left (IsLocalRing.closedPoint K) ∈ Set.range f.left := hp
  obtain ⟨q,hq⟩ := (SaturatedImageGeometry.point_image_iff f (e.hom ≫ p)).mp hp'
  refine ⟨e.inv ≫ q,?_⟩
  rw [Category.assoc,hq,← Category.assoc,e.inv_hom_id,Category.id_comp]

/-- The retained left source translation has the multiplication value. -/
theorem translation_value (a g : P ⟶ G) :
    a ≫ (RepresentationProjectiveCharts.orbitSourceTranslation G g).hom = g*a := by
  simp only [RepresentationProjectiveCharts.orbitSourceTranslation,MonObj.comp_mul,
    Category.comp_id,comp_toUnit_assoc,toUnit_unit,Category.id_comp]

variable (β : (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ G) → (Y ≅ Y))
  (heq : ∀ g, (RepresentationProjectiveCharts.orbitSourceTranslation G g).hom ≫ f = f ≫ (β g).hom)
include heq in
/-- Genuine rational transitivity on the image, not on the whole ambient target. -/
theorem image_points_transitive (p q : P ⟶ Y)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ Set.range f.left)
    (hq : q.left (IsLocalRing.closedPoint K) ∈ Set.range f.left) :
    ∃ g : P ⟶ G, p ≫ (β g).hom = q := by
  obtain ⟨a,rfl⟩ := point_lift f p hp
  obtain ⟨b,rfl⟩ := point_lift f q hq
  refine ⟨b*a⁻¹,?_⟩
  rw [Category.assoc,← heq,← Category.assoc,translation_value,inv_mul_cancel_right]

include heq in
/-- Dense constructible whole image plus equivariant translations makes
that image open. Closed-point detection reaches all scheme points. -/
theorem isOpen_range [LocallyOfFiniteType Y.hom]
    (hc : IsConstructible (Set.range f.left)) (hd : DenseRange f.left) :
    IsOpen (Set.range f.left) := by
  letI : Nonempty Y.left := ⟨f.left (η[G].left (IsLocalRing.closedPoint K))⟩
  letI : JacobsonSpace Y.left := @LocallyOfFiniteType.jacobsonSpace _ (Spec (.of K)) Y.hom inferInstance inferInstance
  letI : IsNoetherian Y.left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (.of K)) Y.hom inferInstance inferInstance) }
  obtain ⟨U,hU,hUn,hUI⟩ := ConstructibleInterior.exists_open (Set.range f.left) hc hd
  let V : Set Y.left := ⋃ g : P ⟶ G, (β g).hom.left '' U
  have hV : IsOpen V := isOpen_iUnion fun g => (Scheme.homeoOfIso ((Over.forget _).mapIso (β g))).isOpenMap _ hU
  have hVI : V ⊆ Set.range f.left := by
    rintro x ⟨S,⟨g,rfl⟩,hx⟩
    exact (OrbitTranslationGeometry.image_stable f.left
      ((Over.forget _).mapIso (RepresentationProjectiveCharts.orbitSourceTranslation G g))
      ((Over.forget _).mapIso (β g)) (congrArg (fun t => t.left) (heq g))) ▸
        Set.image_mono hUI hx
  obtain ⟨y,hyU,hyc⟩ := nonempty_inter_closedPoints hUn hU.isLocallyClosed
  change IsClosed ({y} : Set Y.left) at hyc
  have hclosed : ∀ x, IsClosed ({x} : Set Y.left) → x ∈ Set.range f.left → x ∈ V := by
    intro x hxc hx
    have hpy : (GroupFlatOpen.point (K := K) (H := Y) y hyc).left (IsLocalRing.closedPoint K) ∈ Set.range f.left := by
      rw [GroupFlatOpen.point_value (K := K) (H := Y) y hyc]
      exact hUI hyU
    have hpx : (GroupFlatOpen.point (K := K) (H := Y) x hxc).left (IsLocalRing.closedPoint K) ∈ Set.range f.left := by
      rw [GroupFlatOpen.point_value (K := K) (H := Y) x hxc]
      exact hx
    obtain ⟨g,hg⟩ := image_points_transitive f β heq _ _ hpy hpx
    have h := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) hg
    change (β g).hom.left ((GroupFlatOpen.point y hyc).left (IsLocalRing.closedPoint K)) =
      (GroupFlatOpen.point x hxc).left (IsLocalRing.closedPoint K) at h
    rw [GroupFlatOpen.point_value (K := K) (H := Y) y hyc,GroupFlatOpen.point_value (K := K) (H := Y) x hxc] at h
    exact Set.mem_iUnion.mpr ⟨g,y,hyU,h⟩
  have hVc : IsConstructible V := (TopologicalSpace.NoetherianSpace.isCompact V).isConstructible hV
  have hIV : Set.range f.left ⊆ V := by
    intro x hx
    by_contra hxV
    obtain ⟨z,hz,hzc⟩ := ConstructibleImage.exists_closed (Set.range f.left \ V)
      (hc.sdiff hVc) ⟨x,hx,hxV⟩
    exact hz.2 (hclosed z hzc hz.1)
  rw [Set.Subset.antisymm hIV hVI]
  exact hV
end LocalDensityMass.ConstructibleOrbitOpen

namespace LocalDensityMass.OpenFactor
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {G Y : Over B}

abbrev object (U : Y.left.Opens) : Over B := Over.mk (U.ι ≫ Y.hom)

def inclusion (U : Y.left.Opens) : object U ⟶ Y := Over.homMk U.ι rfl

/-- Open lift, binding its source and target before specialization. -/
def lift (f : G ⟶ Y) (U : Y.left.Opens) (h : Set.range f.left ⊆ (U : Set Y.left)) :
    G ⟶ object U :=
  by
    let q : G.left ⟶ U := IsOpenImmersion.lift U.ι f.left (by rw [Scheme.Opens.range_ι];exact h)
    have hq : q ≫ U.ι = f.left := IsOpenImmersion.lift_fac _ _ _
    exact Over.homMk q (by
      change q ≫ (U.ι ≫ Y.hom) = G.hom
      rw [← Category.assoc,hq]
      exact f.w)

theorem lift_inclusion (f : G ⟶ Y) (U : Y.left.Opens) (h : Set.range f.left ⊆ (U : Set Y.left)) :
    lift f U h ≫ inclusion U = f := by
  apply Over.OverMorphism.ext
  change IsOpenImmersion.lift U.ι f.left _ ≫ U.ι = f.left
  exact IsOpenImmersion.lift_fac _ _ _
end LocalDensityMass.OpenFactor
