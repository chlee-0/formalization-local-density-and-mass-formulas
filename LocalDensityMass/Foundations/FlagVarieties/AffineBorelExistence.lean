import LocalDensityMass.Foundations.GroupSchemes.ConnectedGroupIrreducibleCore
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Milne17.6:maximal connected solvable closed subgroups over a closed
field. Solvability is an explicit finite normal series;whole commutator
containment expresses its commutative factors. A minimum whole prime-kernel
height constructs maximality, without a Borel or dimension certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj commutatorElement
universe u
namespace LocalDensityMass.BorelSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- A finite normal series, with whole commutative-factor equations.
No point-surjectivity of an unrelated quotient is asserted. -/
inductive HasSolvableSeries : (H : Over (NaiveOrthogonal.Base (A := k))) → [GrpObj H] → Prop
  | trivial {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ H), p = 1) :
      HasSolvableSeries H
  | step {H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [GrpObj N] (j : N ⟶ H) [IsMonHom j] [IsClosedImmersion j.left]
      (normal : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
      (commutators : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x y : X ⟶ H),
        ∃ z : X ⟶ N, z ≫ j = ⁅x,y⁆)
      (series : HasSolvableSeries N) : HasSolvableSeries H

/-- A series makes every scheme-test point group solvable,including
nonaffine/nonreduced tests. Each quotient here is an abstract group quotient. -/
theorem HasSolvableSeries.points {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
    (h : HasSolvableSeries H) : ∀ X : Over (NaiveOrthogonal.Base (A := k)), Group.IsSolvable (X ⟶ H) := by
  induction h with
  | trivial ht =>
    intro X
    letI : Subsingleton (X ⟶ _) := ⟨fun p q => (ht X p).trans (ht X q).symm⟩
    infer_instance
  | @step H N _ _ j _ _ hn hc hs ih =>
    intro X
    let f := GroupSchemeKernel.pointHom j X
    letI : Group.IsSolvable (X ⟶ N) := ih X
    letI : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
    letI : f.range.Normal := hn X
    have hcomm : _root_.commutator (X ⟶ H) ≤ f.range := by
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      obtain ⟨z,hz⟩ := hc X x y
      exact ⟨z,hz⟩
    letI : IsMulCommutative ((X ⟶ H) ⧸ f.range) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
    exact Group.isSolvable_of_subgroup_quotient f.range

/-- Commutativity supplies an length-one normal series. -/
theorem HasSolvableSeries.of_commutative (H : Over (NaiveOrthogonal.Base (A := k)))
    [GrpObj H] [IsCommMonObj H] : HasSolvableSeries H := by
  letI : IsClosedImmersion η[H].left := GroupSchemeKernel.unit_closed
  apply HasSolvableSeries.step (η[H])
  · intro X
    have he : (GroupSchemeKernel.pointHom η[H] X).range = ⊥ := by
      apply bot_unique
      rintro p ⟨q,rfl⟩
      change q ≫ η[H] = 1
      rw [show q = 1 from Subsingleton.elim _ _,MonObj.one_comp]
    rw [he]
    infer_instance
  · intro X x y
    refine ⟨1,?_⟩
    rw [MonObj.one_comp]
    simp [commutatorElement_def,mul_comm]
  · exact HasSolvableSeries.trivial (fun X p => Subsingleton.elim _ _)

/-- A connected smooth closed solvable subgroup of the G. -/
structure Candidate (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] where
  object : Over (NaiveOrthogonal.Base (A := k))
  group : GrpObj object
  inclusion : object ⟶ G
  group_hom : IsMonHom inclusion
  closed : IsClosedImmersion inclusion.left
  affine : IsAffine object.left
  smooth : Smooth object.hom
  connected : ConnectedSpace object.left
  series : HasSolvableSeries object
attribute [instance] Candidate.group Candidate.group_hom Candidate.closed Candidate.affine
  Candidate.smooth Candidate.connected
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]

/-- The unit supplies an candidate,including a length-zero series. -/
def unit : Candidate G where
  object := 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))
  group := inferInstance
  inclusion := η[G]
  group_hom := inferInstance
  closed := GroupSchemeKernel.unit_closed
  affine := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  smooth := by change Smooth (𝟙 (NaiveOrthogonal.Base (A := k))); infer_instance
  connected := inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))
  series := .trivial (fun X p => Subsingleton.elim _ _)

/-- Whole base-field defining ideal;never its radical. -/
def ideal (B : Candidate G) : Ideal (NaiveOrthogonal.globalRing G) :=
  RingHom.ker (NaiveOrthogonal.globalPullback B.inclusion).toRingHom

variable [IsAlgClosed k] [LocallyOfFiniteType G.hom]

/-- Smooth connected subgroup geometry derives integrality internally. -/
theorem integral (B : Candidate G) : IsIntegral B.object.left := by
  letI : LocallyOfFiniteType B.object.hom := by
    rw [← B.inclusion.w]
    infer_instance
  letI : IsNoetherian B.object.left :=
    { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of k)) B.object.hom inferInstance inferInstance) }
  letI : IsReduced B.object.left := by
    letI : Algebra.Smooth k (NaiveOrthogonal.globalRing B.object) := AffineReducedField.global_smooth B.object
    letI : _root_.IsReduced (NaiveOrthogonal.globalRing B.object) := SmoothFieldReduced.reduced (K := k)
    letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing B.object))) :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of (NaiveOrthogonal.globalRing B.object))))
    exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso B.object)).hom
  letI : IrreducibleSpace B.object.left := ConnectedGroupIrreducible.irreducible _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The Gamma kernel is prime,from connected geometry. -/
theorem ideal_prime (B : Candidate G) : (ideal G B).IsPrime := by
  letI := integral G B
  exact RingHom.ker_isPrime (NaiveOrthogonal.globalPullback B.inclusion).toRingHom

/-- Finite height is derived from Noetherianity of Gamma G. -/
theorem ideal_finite (B : Candidate G) : (ideal G B).FiniteHeight := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing G) := Algebra.FiniteType.isNoetherianRing k _
  infer_instance

def height (B : Candidate G) : ℕ := (ideal G B).height.toNat

theorem height_cast (B : Candidate G) : (height G B : ENat) = (ideal G B).height := by
  letI := ideal_prime G B
  letI := ideal_finite G B
  exact ENat.natCast_toNat (Ideal.height_ne_top_of_isPrime (I := ideal G B))

/-- A factor into a larger subgroup reverses both whole ideal inclusions. -/
theorem ideal_le_of_factor (B M : Candidate G) (f : B.object ⟶ M.object)
    (hf : f ≫ M.inclusion = B.inclusion) : ideal G M ≤ ideal G B := by
  intro r hr
  change NaiveOrthogonal.globalPullback B.inclusion r = 0
  have he : NaiveOrthogonal.globalPullback B.inclusion =
      (NaiveOrthogonal.globalPullback f).comp (NaiveOrthogonal.globalPullback M.inclusion) := by
    rw [← hf]
    ext x
    simp [NaiveOrthogonal.globalPullback] <;> rfl
  rw [he,AlgHom.comp_apply]
  change NaiveOrthogonal.globalPullback M.inclusion r = 0 at hr
  rw [hr,map_zero]

/-- Minimum prime height produces a candidate with no proper enlargement. -/
theorem exists_minimum : ∃ B : Candidate G, ∀ M : Candidate G, height G B ≤ height G M := by
  classical
  let P : ℕ → Prop := fun n => ∃ B : Candidate G, height G B = n
  have hP : ∃ n, P n := ⟨height G (unit G),unit G,rfl⟩
  obtain ⟨B,hB⟩ := Nat.find_spec hP
  refine ⟨B,fun M => ?_⟩
  rw [hB]
  exact Nat.find_min' hP ⟨M,rfl⟩

/-- Minimum height forces equality of entire defining ideals, not only geometric points. -/
theorem ideal_eq_of_minimum (B : Candidate G)
    (hB : ∀ M : Candidate G, height G B ≤ height G M)
    (M : Candidate G) (f : B.object ⟶ M.object) (hf : f ≫ M.inclusion = B.inclusion) :
    ideal G M = ideal G B := by
  letI := ideal_prime G M
  letI := ideal_finite G M
  apply Ideal.eq_of_le_of_height_le (ideal G M) (ideal_le_of_factor G B M f hf)
  rw [← height_cast G B,← height_cast G M]
  exact_mod_cast hB M

/-- Equal whole ideals construct unique reverse lifts on every scheme test. -/
theorem reverse_lifts (B M : Candidate G) (he : ideal G B = ideal G M)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ M.object) :
    ∃! q : X ⟶ B.object, q ≫ B.inclusion = p ≫ M.inclusion := by
  apply (AffineClosedSubgroupCoordinates.point_factor_iff B.inclusion X (p ≫ M.inclusion)).mp
  have hm := (AffineClosedSubgroupCoordinates.point_factor_iff M.inclusion X (p ≫ M.inclusion)).mpr
    ⟨p,rfl,fun q hq => by
      letI : Mono M.inclusion := Over.mono_of_mono_left _
      exact (cancel_mono M.inclusion).mp hq⟩
  change ideal G B ≤ _
  rw [he]
  exact hm

/-- Borel maximality:every enlargement has an inverse group factor. -/
def IsMaximal (B : Candidate G) : Prop :=
  ∀ (M : Candidate G) (f : B.object ⟶ M.object), f ≫ M.inclusion = B.inclusion →
    ∃ g : M.object ⟶ B.object, IsMonHom g ∧ g ≫ B.inclusion = M.inclusion ∧
      f ≫ g = 𝟙 B.object ∧ g ≫ f = 𝟙 M.object

/-- Equality of whole ideals turns every enlargement into both inverse group maps. -/
theorem isMaximal_of_ideal_eq (B : Candidate G)
    (hB : ∀ (M : Candidate G) (f : B.object ⟶ M.object),
      f ≫ M.inclusion = B.inclusion → ideal G M = ideal G B) : IsMaximal G B := by
  intro M f hf
  obtain ⟨g,hg,hu⟩ := reverse_lifts G B M (hB M f hf).symm M.object (𝟙 _)
  rw [Category.id_comp] at hg
  letI : Mono B.inclusion := Over.mono_of_mono_left _
  letI : Mono M.inclusion := Over.mono_of_mono_left _
  have hgmon : IsMonHom g := GroupSchemeKernel.factor_isMonHom B.inclusion M.inclusion g hg
  refine ⟨g,hgmon,hg,?_,?_⟩
  · apply (cancel_mono B.inclusion).mp
    simp only [Category.assoc,hg,hf,Category.id_comp]
  · apply (cancel_mono M.inclusion).mp
    simp only [Category.assoc,hf,hg,Category.id_comp]

/-- A maximal connected solvable closed subgroup is constructed internally. -/
theorem exists_maximal : ∃ B : Candidate G, IsMaximal G B := by
  obtain ⟨B,hB⟩ := exists_minimum G
  exact ⟨B,isMaximal_of_ideal_eq G B (ideal_eq_of_minimum G B hB)⟩

/-- Every connected solvable closed subgroup is contained in an maximal one. No pre-existing Borel or dimension bound is supplied. -/
theorem exists_maximal_above (S : Candidate G) :
    ∃ B : Candidate G, IsMaximal G B ∧
      ∃ i : S.object ⟶ B.object, IsMonHom i ∧ i ≫ B.inclusion = S.inclusion := by
  classical
  let P : ℕ → Prop := fun n => ∃ (M : Candidate G) (i : S.object ⟶ M.object),
    i ≫ M.inclusion = S.inclusion ∧ height G M = n
  have hP : ∃ n, P n := ⟨height G S,S,𝟙 _,Category.id_comp _,rfl⟩
  obtain ⟨B,i,hi,hB⟩ := Nat.find_spec hP
  have hb : IsMaximal G B := by
    apply isMaximal_of_ideal_eq G B
    intro M f hf
    letI := ideal_prime G M
    letI := ideal_finite G M
    apply Ideal.eq_of_le_of_height_le (ideal G M) (ideal_le_of_factor G B M f hf)
    rw [← height_cast G B,← height_cast G M]
    have hn : height G B ≤ height G M := by
      rw [hB]
      apply Nat.find_min' hP
      exact ⟨M,i ≫ f,by rw [Category.assoc,hf,hi],rfl⟩
    exact_mod_cast hn
  letI : Mono B.inclusion := Over.mono_of_mono_left _
  exact ⟨B,hb,i,GroupSchemeKernel.factor_isMonHom B.inclusion S.inclusion i hi,hi⟩
/-- A commutative smooth connected closed subgroup has an Borel
overgroup, with its inclusion triangle. No series/Borel certificate. -/
theorem exists_maximal_containing_commutative
    {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H] [IsCommMonObj H]
    [IsAffine H.left] [Smooth H.hom] [ConnectedSpace H.left]
    (j : H ⟶ G) [IsMonHom j] [IsClosedImmersion j.left] :
    ∃ B : Candidate G, IsMaximal G B ∧
      ∃ i : H ⟶ B.object, IsMonHom i ∧ i ≫ B.inclusion = j := by
  let S : Candidate G := ⟨H,inferInstance,j,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,HasSolvableSeries.of_commutative H⟩
  exact exists_maximal_above G S
end LocalDensityMass.BorelSubgroup
