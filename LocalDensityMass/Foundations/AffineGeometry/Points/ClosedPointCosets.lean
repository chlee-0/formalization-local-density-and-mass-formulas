import LocalDensityMass.Foundations.FlatDescent.GroupFlatFromOpen
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore
import Mathlib.GroupTheory.Index

/-! Closed points and translated closed cosets.
No topology or continuity certificate on the abstract point group is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosedPointCosets
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
local notation "P" => affine (A := k) k

/-- Left multiplication morphism,including its scalar point conversion. -/
def leftTranslation (g : P ⟶ G) : G ⟶ G :=
  lift (toUnit G ≫ (ComponentAffine.sameFieldTestIso (k := k)).inv ≫ g) (𝟙 G) ≫ μ[G]

/-- Left translation has exactly the point multiplication. -/
theorem left_translation_point (g p : P ⟶ G) :
    p ≫ leftTranslation G g = g*p := by
  simp only [leftTranslation,comp_lift_assoc,Category.comp_id,comp_toUnit_assoc]
  have h : toUnit P ≫ (ComponentAffine.sameFieldTestIso (k := k)).inv = 𝟙 _ := by
    rw [show toUnit P = (ComponentAffine.sameFieldTestIso (k := k)).hom from Subsingleton.elim _ _,Iso.hom_inv_id]
  rw [← Category.assoc,h,Category.id_comp]
  rfl

/-- Translated zero locus on same G. -/
def cosetSet (Z : Set G.left) (g : P ⟶ G) : Set G.left :=
  (leftTranslation G g⁻¹).left ⁻¹' Z

theorem cosetSet_closed (Z : Set G.left) (hZ : IsClosed Z) (g : P ⟶ G) :
    IsClosed (cosetSet G Z g) := hZ.preimage (leftTranslation G g⁻¹).left.continuous

/-- Base-field point membership in the whole translated closed subset. -/
theorem cosetSet_point_iff (Z : Set G.left) (H : Subgroup (P ⟶ G))
    (hH : ∀ p : P ⟶ G, p.left (IsLocalRing.closedPoint k) ∈ Z ↔ p ∈ H)
    (g p : P ⟶ G) :
    p.left (IsLocalRing.closedPoint k) ∈ cosetSet G Z g ↔ g⁻¹*p ∈ H := by
  have he := congrArg (fun q => q.left (IsLocalRing.closedPoint k)) (left_translation_point G g⁻¹ p)
  change (leftTranslation G g⁻¹).left
    (p.left (IsLocalRing.closedPoint k)) ∈ Z ↔ _
  change (leftTranslation G g⁻¹).left (p.left (IsLocalRing.closedPoint k)) =
    (g⁻¹*p).left (IsLocalRing.closedPoint k) at he
  rw [he]
  exact hH _

variable [LocallyOfFiniteType G.hom]

/-- Every nonempty locally closed set contains an point. -/
theorem point_in_locallyClosed {Z : Set G.left} (hne : Z.Nonempty) (hZ : IsLocallyClosed Z) :
    ∃ p : P ⟶ G, p.left (IsLocalRing.closedPoint k) ∈ Z := by
  letI : JacobsonSpace G.left := @LocallyOfFiniteType.jacobsonSpace G.left (Spec (.of k)) G.hom inferInstance inferInstance
  obtain ⟨x,hx,hclosed⟩ := nonempty_inter_closedPoints hne hZ
  let p := (ComponentAffine.sameFieldTestIso (k := k)).hom ≫ GroupFlatOpen.point x hclosed
  have hp : p.left (IsLocalRing.closedPoint k) = x := GroupFlatOpen.point_value x hclosed
  exact ⟨p,by rw [hp]; exact hx⟩

/-- A closed locus containing every base-field point is the whole space. -/
theorem closed_eq_univ_of_points (Z : Set G.left) (hZ : IsClosed Z)
    (h : ∀ p : P ⟶ G, p.left (IsLocalRing.closedPoint k) ∈ Z) : Z = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  obtain ⟨p,hp⟩ := point_in_locallyClosed G (Z := Zᶜ) ⟨x,hx⟩ hZ.isOpen_compl.isLocallyClosed
  exact hp (h p)

/-- Finite quotient representatives produce a finite closed cover. -/
theorem cosets_cover (Z : Set G.left) (hZ : IsClosed Z) (H : Subgroup (P ⟶ G))
    [H.FiniteIndex] (hH : ∀ p : P ⟶ G, p.left (IsLocalRing.closedPoint k) ∈ Z ↔ p ∈ H) :
    (⋃ q : (P ⟶ G) ⧸ H, cosetSet G Z q.out) = Set.univ := by
  letI : Finite ((P ⟶ G) ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hc : IsClosed (⋃ q : (P ⟶ G) ⧸ H, cosetSet G Z q.out) :=
    isClosed_iUnion_of_finite (fun q : (P ⟶ G) ⧸ H => cosetSet_closed G Z hZ q.out)
  apply closed_eq_univ_of_points G _ hc
  intro p
  apply Set.mem_iUnion.mpr
  refine ⟨QuotientGroup.mk p,?_⟩
  apply (cosetSet_point_iff G Z H hH _ p).mpr
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk p))

/-- Finite closed cosets and irreducibility force the same subgroup to be all points. -/
theorem eq_top_of_closed_finiteIndex [IrreducibleSpace G.left]
    (Z : Set G.left) (hZ : IsClosed Z) (H : Subgroup (P ⟶ G)) [H.FiniteIndex]
    (hH : ∀ p : P ⟶ G, p.left (IsLocalRing.closedPoint k) ∈ Z ↔ p ∈ H) : H = ⊤ := by
  classical
  letI : Fintype ((P ⟶ G) ⧸ H) := Fintype.ofFinite _
  let t : Finset (Set G.left) := Finset.univ.image (fun q : (P ⟶ G) ⧸ H => cosetSet G Z q.out)
  have ht : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
    exact cosetSet_closed G Z hZ q.out
  have hcover : (Set.univ : Set G.left) ⊆ ⋃₀ (t : Set (Set G.left)) := by
    intro x _
    have hx : x ∈ ⋃ q : (P ⟶ G) ⧸ H, cosetSet G Z q.out := by rw [cosets_cover G Z hZ H hH]; trivial
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨_,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,hq⟩
  obtain ⟨z,hzt,hz⟩ := isIrreducible_iff_sUnion_isClosed.mp (IrreducibleSpace.isIrreducible_univ G.left) t ht hcover
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hzt
  have hall (p : P ⟶ G) : q.out⁻¹*p ∈ H :=
    (cosetSet_point_iff G Z H hH q.out p).mp (hz (Set.mem_univ _))
  have hi : q.out⁻¹ ∈ H := by simpa only [mul_one] using hall 1
  apply top_unique
  intro p _
  have hp := H.mul_mem (H.inv_mem hi) (hall p)
  simpa only [inv_inv,mul_inv_cancel_left] using hp
end LocalDensityMass.ClosedPointCosets
