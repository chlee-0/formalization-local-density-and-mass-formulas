import LocalDensityMass.Foundations.GroupSchemes.CommutatorWordImage
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import LocalDensityMass.Foundations.GroupSchemes.CommutatorClosureMinimality

/-! Milne6.20(b) for the same commutator quotient. Only closed-field points are generated. No arbitrary-test word surjectivity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local instance geometricClosureGroup : GrpObj (closureObject G) := closureGroup G
local instance geometricClosureInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))
local notation "B" => closureAlgebra G

/-- Scalar points retain their prime kernel. -/
theorem point_prime (p : P ⟶ closureObject G) :
    p.left (IsLocalRing.closedPoint k) =
      GeometricImagePoint.prime (AffineEtaleReduction.coordinates B ((ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ p)) := by
  change ((ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ p).left (IsLocalRing.closedPoint k) = _
  conv_lhs => rw [← AffineEtaleReduction.affineMap_coordinates B ((ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ p)]
  rw [show IsLocalRing.closedPoint k = GeometricImagePoint.prime (AlgHom.id k k) from Subsingleton.elim _ _]
  rfl

/-- Image membership constructs the finite tuple and entire point equation. -/
theorem word_point_lift (n : ℕ) (p : P ⟶ closureObject G)
    (hp : p.left (IsLocalRing.closedPoint k) ∈ Set.range (affineMap (wordFactorCoordinates G n)).left) :
    ∃ a : P ⟶ power G n, a ≫ wordFactor G n = p := by
  rw [point_prime] at hp
  obtain ⟨ψ,hψ⟩ := word_image_point_lift G n _ hp
  refine ⟨(ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ affineMap ψ ≫ (wordProductIso G n).hom,?_⟩
  rw [wordFactor]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← affineMap_comp,hψ,affineMap_coordinates]
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Every finite tuple evaluates into the abstract commutator subgroup. -/
theorem word_mem_commutator (n : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ power G n) : a ≫ word G n ∈ _root_.commutator (X ⟶ G) := by
  induction n with
  | zero => simpa only [word,MonObj.comp_one] using (_root_.commutator (X ⟶ G)).one_mem
  | succ n ih =>
    rw [word_substitute]
    exact (_root_.commutator (X ⟶ G)).mul_mem
      (Subgroup.commutator_mem_commutator (by trivial) (by trivial))
      (ih (a ≫ snd _ _ ≫ snd _ _))

/-- Two points of the open image, with a translated-open intersection. -/
theorem open_point_product (U : (closureObject G).left.Opens)
    (hU : (U : Set (closureObject G).left).Nonempty) (c : P ⟶ closureObject G) :
    ∃ p q : P ⟶ closureObject G,
      p.left (IsLocalRing.closedPoint k) ∈ U ∧ q.left (IsLocalRing.closedPoint k) ∈ U ∧ p⁻¹*q = c := by
  letI := closure_integral G
  letI := (closure_geometry G).1
  letI := (closure_geometry G).2.1
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  letI : Algebra.FiniteType k B := inferInstance
  let β := GrpObj.mulRight c
  have hV : IsOpen (β.hom.left ⁻¹' (U : Set (closureObject G).left)) := U.isOpen.preimage β.hom.left.continuous
  have hVn : (β.hom.left ⁻¹' (U : Set (closureObject G).left)).Nonempty := by
    obtain ⟨x,hx⟩ := hU
    obtain ⟨y,hy⟩ := β.hom.left.homeomorph.surjective x
    change β.hom.left y = x at hy
    exact ⟨y,by change β.hom.left y ∈ U; rw [hy]; exact hx⟩
  have hW := nonempty_preirreducible_inter U.isOpen hV hU hVn
  obtain ⟨ε,hε⟩ := GeometricImagePoint.point_in_locallyClosed (K := k) (R := B) hW (U.isOpen.inter hV).isLocallyClosed
  let p : P ⟶ closureObject G := (ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ affineMap ε
  let q := p ≫ β.hom
  have hv : p.left (IsLocalRing.closedPoint k) = GeometricImagePoint.prime ε := by
    rw [point_prime]
    simp only [p,← Category.assoc,Iso.hom_inv_id,Category.id_comp,AffineEtaleReduction.coordinates_affineMap]
    rfl
  refine ⟨p,q,by rw [hv]; exact hε.1,?_,?_⟩
  · change β.hom.left (p.left (IsLocalRing.closedPoint k)) ∈ U
    rw [hv]
    exact hε.2
  · have he : q = p*c := by
      simp only [q,β,GrpObj.mulRight_hom,comp_lift_assoc,Category.comp_id,
        comp_toUnit_assoc,toUnit_unit,Category.id_comp,Hom.mul_def]
    rw [he,inv_mul_cancel_left]

/-- Exact geometric-point image equality,with no GROUP split or model replacement. -/
theorem closure_points_eq_commutator :
    (GroupSchemeKernel.pointHom (closureInclusion G) P).range = _root_.commutator (P ⟶ G) := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    obtain ⟨n,U,hU,_,hs⟩ := exists_word_open G
    obtain ⟨p,q,hp,hq,he⟩ := open_point_product G U hU c
    obtain ⟨a,ha⟩ := word_point_lift G n p (hs hp)
    obtain ⟨b,hb⟩ := word_point_lift G n q (hs hq)
    have hp' : p ≫ closureInclusion G ∈ _root_.commutator (P ⟶ G) := by
      rw [← ha,Category.assoc,wordFactor_triangle]
      exact word_mem_commutator G n P a
    have hq' : q ≫ closureInclusion G ∈ _root_.commutator (P ⟶ G) := by
      rw [← hb,Category.assoc,wordFactor_triangle]
      exact word_mem_commutator G n P b
    change c ≫ closureInclusion G ∈ _root_.commutator (P ⟶ G)
    rw [← he,MonObj.mul_comp,GrpObj.inv_comp]
    exact (_root_.commutator (P ⟶ G)).mul_mem ((_root_.commutator (P ⟶ G)).inv_mem hp') hq'
  · exact commutator_le_closure G P

/-- ONE finite length suffices for all closed-field points. The reverse-and-concatenate tuple is constructed. No arbitrary-test surjectivity. -/
theorem exists_word_points_surjective : ∃ n : ℕ,
    ∀ c : P ⟶ closureObject G, ∃ a : P ⟶ power G (n+n),
      a ≫ wordFactor G (n+n) = c := by
  letI : Mono (closureInclusion G) := by
    letI := closure_closed G
    exact Over.mono_of_mono_left _
  obtain ⟨n,U,hU,_,hs⟩ := exists_word_open G
  refine ⟨n,fun c => ?_⟩
  obtain ⟨p,q,hp,hq,he⟩ := open_point_product G U hU c
  obtain ⟨a,ha⟩ := word_point_lift G n p (hs hp)
  obtain ⟨b,hb⟩ := word_point_lift G n q (hs hq)
  refine ⟨append G n n (reverse G n a) b,?_⟩
  apply (cancel_mono (closureInclusion G)).mp
  rw [Category.assoc,wordFactor_triangle,append_word,reverse_word]
  have ha' : a ≫ word G n = p ≫ closureInclusion G := by
    rw [← wordFactor_triangle,← Category.assoc,ha]
  have hb' : b ≫ word G n = q ≫ closureInclusion G := by
    rw [← wordFactor_triangle,← Category.assoc,hb]
  rw [ha',hb',← GrpObj.inv_comp,← MonObj.mul_comp,he]
end LocalDensityMass.CommutatorWords
