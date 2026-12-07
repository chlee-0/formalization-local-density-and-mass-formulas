import LocalDensityMass.Invariants.QuadraticParity
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

/-! Field-level symmetry operators for the quadratic polar.
No residual object, tangent certificate or geometric conclusion is supplied here. -/
noncomputable section
open Module Submodule
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (Q : QuadraticForm K V)

/-- The author's T(v,w), with the inverse interpreted in the base field. -/
def symmetrySpanOperator (v w : V) : Module.End K V :=
  (Q v)⁻¹ • ((Q.polarBilin.flip v).smulRight w + (Q.polarBilin.flip w).smulRight v)

theorem symmetrySpanOperator_apply (v w x : V) :
    symmetrySpanOperator Q v w x =
      (Q v)⁻¹ • (QuadraticMap.polar Q x v • w + QuadraticMap.polar Q x w • v) := rfl

/-- Zero quadratic radical does not mean that the whole polar is nondegenerate. -/
theorem polarRadical_quadratic_ne_zero (hQ : radical Q = ⊥)
    {x : V} (hx : x ∈ polarRadical Q) (h0 : x ≠ 0) : Q x ≠ 0 := by
  intro hz
  have he := (polarRadical_zero_iff Q hQ ⟨x,hx⟩).mp hz
  exact h0 (congrArg Subtype.val he)

/-- Perfectness supplies square roots on the polar kernel, without finiteness of K. -/
theorem polarRadical_finrank_le_one_of_perfect [PerfectField K]
    (hQ : radical Q = ⊥) : Module.finrank K (polarRadical Q) ≤ 1 := by
  classical
  apply finrank_le_one_iff.mpr
  by_cases hn : ∃ x : polarRadical Q, x ≠ 0
  · obtain ⟨x,hx⟩ := hn
    have hqx : Q x ≠ 0 := fun h => hx ((polarRadical_zero_iff Q hQ x).mp h)
    refine ⟨x,fun y => ?_⟩
    let t : K := (powMulEquiv K 2).symm (Q y / Q x)
    have ht : t^2 = Q y / Q x := powMulEquiv_symm_pow_p K 2 _
    have hmul : t^2 * Q x = Q y := (eq_div_iff hqx).mp ht
    have hzero : Q ((y-t • x : polarRadical Q) : V) = 0 := by
      simp only [Submodule.coe_sub, Submodule.coe_smul]
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg, Q.map_smul]
      have hp : QuadraticMap.polar Q (y : V) (-(t • (x : V))) = 0 :=
        LinearMap.congr_fun y.property _
      rw [hp]
      change Q y + (t*t)*Q x + 0 = 0
      rw [← pow_two, hmul]
      have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
      rw [add_zero, ← two_mul, ht, zero_mul]
    have he := (polarRadical_zero_iff Q hQ (y-t • x)).mp hzero
    exact ⟨t,(sub_eq_zero.mp he).symm⟩
  · push_neg at hn
    exact ⟨0,fun y => ⟨0,by simp [hn y]⟩⟩

private theorem anisotropic_span [Infinite K] (hQ : radical Q = ⊥) :
    ⊤ ≤ Submodule.span K {v : V | Q v ≠ 0} := by
  classical
  by_cases hz : ∀ v : V, Q v = 0
  · intro v _
    have hr : v ∈ radical Q := ⟨hz v,fun x => by simp [QuadraticMap.polar,hz]⟩
    rw [hQ] at hr
    simpa only [show v = 0 from hr] using (Submodule.span K {v : V | Q v ≠ 0}).zero_mem
  · push_neg at hz
    obtain ⟨w,hw⟩ := hz
    intro x _
    by_cases hx : Q x = 0
    · obtain ⟨t,_,ht⟩ := (Set.infinite_univ : (Set.univ : Set K).Infinite).exists_notMem_finset
        ({0,-QuadraticMap.polar Q x w / Q w} : Finset K)
      have ht0 : t ≠ 0 := by intro he; exact ht (by simp [he])
      have htbad : t ≠ -QuadraticMap.polar Q x w / Q w := by
        intro he; exact ht (by simp [he])
      have hc : t * Q w + QuadraticMap.polar Q x w ≠ 0 := by
        intro he
        apply htbad
        apply (eq_div_iff hw).mpr
        linear_combination he
      have hy : Q (x+t • w) ≠ 0 := by
        rw [QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_right, hx]
        change 0 + (t*t)*Q w + t*QuadraticMap.polar Q x w ≠ 0
        convert mul_ne_zero ht0 hc using 1 <;> ring
      have hm := (Submodule.span K {v : V | Q v ≠ 0}).sub_mem
        (Submodule.subset_span hy)
        ((Submodule.span K {v : V | Q v ≠ 0}).smul_mem t (Submodule.subset_span hw))
      simpa only [add_sub_cancel_right] using hm
    · exact Submodule.subset_span hx

private def basisFinIndex {ι : Type*} (b : Basis ι K V) : ι ≃ Fin (Module.finrank K V) := by
  classical
  letI := FiniteDimensional.fintypeBasisIndex b
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b])

private theorem radical_line_generator (hP : Module.finrank K (polarRadical Q) ≤ 1)
    (hp : polarRadical Q ≠ ⊥) : ∃ z : V, z ≠ 0 ∧ z ∈ polarRadical Q ∧
      polarRadical Q = K ∙ z := by
  obtain ⟨z,hz⟩ := finrank_le_one_iff.mp hP
  have hz0 : z ≠ 0 := by
    intro he
    apply hp
    apply le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨c,hc⟩ := hz ⟨v,hv⟩
    rw [he,smul_zero] at hc
    exact (congrArg Subtype.val hc).symm
  have hv0 : (z : V) ≠ 0 := fun he => hz0 (Subtype.ext he)
  refine ⟨z,hv0,z.property,le_antisymm ?_ ?_⟩
  · intro v hv
    obtain ⟨c,hc⟩ := hz ⟨v,hv⟩
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr z.property)

/-- An anisotropic basis containing a generator of the polar radical when nonzero.
The explicit bound is the permitted infinite-field helper contract. -/
theorem exists_anisotropic_basis [Infinite K] (hQ : radical Q = ⊥)
    (hP : Module.finrank K (polarRadical Q) ≤ 1) :
    ∃ b : Basis (Fin (Module.finrank K V)) K V,
      (∀ a, Q (b a) ≠ 0) ∧
      (polarRadical Q ≠ ⊥ → ∃ a, polarRadical Q = K ∙ b a) := by
  classical
  have hs := anisotropic_span Q hQ
  by_cases hp : polarRadical Q = ⊥
  · let b := Basis.ofSpan hs
    let E := basisFinIndex b
    refine ⟨b.reindex E,?_,fun hn => False.elim (hn hp)⟩
    intro a
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs (Set.mem_range_self (E.symm a))
  · obtain ⟨z,hz0,hzP,hline⟩ := radical_line_generator Q hP hp
    have hqz := polarRadical_quadratic_ne_zero Q hQ hzP hz0
    have hli : LinearIndepOn K id ({z} : Set V) := LinearIndepOn.singleton hz0
    have hsub : ({z} : Set V) ⊆ {v : V | Q v ≠ 0} := Set.singleton_subset_iff.mpr hqz
    let b := Basis.extendLe hli hsub hs
    let E := basisFinIndex b
    have hzrange : z ∈ Set.range b := Basis.subset_extendLe hli hsub hs (by simp)
    obtain ⟨i,hi⟩ := hzrange
    refine ⟨b.reindex E,?_,fun _ => ⟨E i,?_⟩⟩
    · intro a
      rw [Basis.reindex_apply]
      exact Basis.extendLe_subset hli hsub hs (Set.mem_range_self (E.symm a))
    · simpa only [Basis.reindex_apply, Equiv.symm_apply_apply,hi] using hline

private theorem polar_represents (f : Module.Dual K V)
    (hf : polarRadical Q ≤ LinearMap.ker f) :
    ∃ x : V, ∀ y : V, QuadraticMap.polar Q x y = f y := by
  let B := Q.polarBilin
  let fbar := (LinearMap.ker B).liftQ f hf
  let l : LinearMap.range B →ₗ[K] K := fbar.comp B.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := LinearMap.exists_extend l
  obtain ⟨x,hx⟩ := (Module.bijective_dual_eval K V).surjective g
  refine ⟨x,fun y => ?_⟩
  calc
    QuadraticMap.polar Q x y = QuadraticMap.polar Q y x := QuadraticMap.polar_comm Q x y
    _ = g (B y) := congrArg (fun h : Module.Dual K (Module.Dual K V) => h (B y)) hx
    _ = l ⟨B y,LinearMap.mem_range_self B y⟩ :=
      LinearMap.congr_fun hg ⟨B y,LinearMap.mem_range_self B y⟩
    _ = f y := by
      show fbar (B.quotKerEquivRange.symm ⟨B y,LinearMap.mem_range_self B y⟩) = f y
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl

/-- Construct polar duals for every coordinate which is not the radical coordinate. -/
theorem exists_polar_dual_family {m : ℕ} (b : Basis (Fin m) K V)
    (hb : ∀ a, Q (b a) ≠ 0)
    (hrad : polarRadical Q = ⊥ ∨ ∃ r, polarRadical Q = K ∙ b r) :
    ∀ a, (polarRadical Q = ⊥ ∨ ¬ polarRadical Q = K ∙ b a) →
      ∃ x, QuadraticMap.polar Q x (b a) = 1 ∧
        ∀ c ≠ a, QuadraticMap.polar Q x (b c) = 0 := by
  classical
  intro a ha
  have hf : polarRadical Q ≤ LinearMap.ker (b.coord a) := by
    intro z hz
    change b.coord a z = 0
    rcases hrad with hzero | ⟨r,hr⟩
    · have hz0 : z = 0 := by simpa only [hzero,Submodule.mem_bot] using hz
      rw [hz0,map_zero]
    · by_cases hzero : polarRadical Q = ⊥
      · have hz0 : z = 0 := by simpa only [hzero,Submodule.mem_bot] using hz
        rw [hz0,map_zero]
      · have hne : r ≠ a := by
          intro he
          rcases ha with ha | ha
          · exact hzero ha
          · exact ha (by simpa [he] using hr)
        rw [hr,Submodule.mem_span_singleton] at hz
        obtain ⟨c,rfl⟩ := hz
        simp [Basis.coord_apply,hne]
  obtain ⟨x,hx⟩ := polar_represents Q (b.coord a) hf
  refine ⟨x,?_,fun c hc => ?_⟩
  · simpa [Basis.coord_apply] using hx (b a)
  · simpa [Basis.coord_apply,hc] using hx (b c)

private theorem basis_span_ne {m : ℕ} (b : Basis (Fin m) K V)
    {a c : Fin m} (hac : a ≠ c) : (K ∙ b a : Submodule K V) ≠ K ∙ b c := by
  intro he
  have hm : b c ∈ (K ∙ b a : Submodule K V) := by
    rw [he]
    exact Submodule.subset_span (by simp)
  obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hm
  have hv := congrArg (fun x : V => b.coord c x) hu
  have hz : (0 : K) = 1 := by simpa [Basis.coord_apply,hac] using hv
  exact zero_ne_one hz

private theorem operator_coordinate {m : ℕ} (b : Basis (Fin m) K V)
    (p : {p : Fin m × Fin m // p.1 < p.2}) (x : V)
    (hx : QuadraticMap.polar Q x (b p.1.1) = 1)
    (hx' : ∀ c ≠ p.1.1, QuadraticMap.polar Q x (b c) = 0)
    (q : {p : Fin m × Fin m // p.1 < p.2}) :
    b.coord p.1.2 (symmetrySpanOperator Q (b q.1.1) (b q.1.2) x) =
      if q = p then (Q (b p.1.1))⁻¹ else 0 := by
  classical
  have hpol (c : Fin m) : QuadraticMap.polar Q x (b c) = if c = p.1.1 then 1 else 0 := by
    by_cases hc : c = p.1.1
    · simpa [hc] using hx
    · simpa [hc] using hx' c hc
  rw [symmetrySpanOperator_apply, map_smul, map_add, map_smul, map_smul]
  simp only [hpol, Basis.coord_apply, b.repr_self_apply, smul_eq_mul]
  by_cases hi : q.1.1 = p.1.1
  · by_cases hj : q.1.2 = p.1.2
    · have he : q = p := Subtype.ext (Prod.ext hi hj)
      subst q
      simp [ne_of_lt p.property,ne_of_gt p.property]
    · have hqa : q.1.2 ≠ p.1.1 := by have := q.property; omega
      have hqp : q ≠ p := fun he => hj (congrArg (fun r => r.1.2) he)
      simp [hi,hj,hqa,hqp]
  · by_cases hj : q.1.2 = p.1.1
    · have hqb : q.1.1 ≠ p.1.2 := by have := q.property; have := p.property; omega
      have hqp : q ≠ p := fun he => hi (congrArg (fun r => r.1.1) he)
      simp [hi,hj,hqb,hqp]
    · have hqp : q ≠ p := fun he => hi (congrArg (fun r => r.1.1) he)
      simp [hi,hj,hqp]

/-- The polar duals are helper inputs here. The packaged theorem constructs them. -/
theorem symmetrySpanOperators_linearIndependent {m : ℕ} (b : Basis (Fin m) K V)
    (hb : ∀ a, Q (b a) ≠ 0)
    (hdual : ∀ a, (∃ c, a < c) → ∃ x,
      QuadraticMap.polar Q x (b a) = 1 ∧
        ∀ c ≠ a, QuadraticMap.polar Q x (b c) = 0) :
    LinearIndependent K (fun p : {p : Fin m × Fin m // p.1 < p.2} =>
      symmetrySpanOperator Q (b p.1.1) (b p.1.2)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  obtain ⟨x,hx,hx'⟩ := hdual p.1.1 ⟨p.1.2,p.property⟩
  have hvalue := operator_coordinate Q b p x hx hx'
  have he : c p * (Q (b p.1.1))⁻¹ = 0 := by
    calc
      _ = ∑ q : {p : Fin m × Fin m // p.1 < p.2},
          c q * b.coord p.1.2 (symmetrySpanOperator Q (b q.1.1) (b q.1.2) x) := by
        simp only [hvalue,mul_ite,mul_zero]
        simp
      _ = b.coord p.1.2 ((∑ q : {p : Fin m × Fin m // p.1 < p.2},
          c q • symmetrySpanOperator Q (b q.1.1) (b q.1.2)) x) := by
        simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
      _ = 0 := by rw [LinearMap.congr_fun hc x,LinearMap.zero_apply,map_zero]
  exact (mul_eq_zero.mp he).resolve_right (inv_ne_zero (hb p.1.1))

theorem finrank_span_symmetrySpanOperators {m : ℕ} (b : Basis (Fin m) K V)
    (hb : ∀ a, Q (b a) ≠ 0)
    (hdual : ∀ a, (∃ c, a < c) → ∃ x,
      QuadraticMap.polar Q x (b a) = 1 ∧
        ∀ c ≠ a, QuadraticMap.polar Q x (b c) = 0) :
    Module.finrank K (Submodule.span K (Set.range
      (fun p : {p : Fin m × Fin m // p.1 < p.2} =>
        symmetrySpanOperator Q (b p.1.1) (b p.1.2)))) = Nat.choose m 2 := by
  classical
  rw [finrank_span_eq_card (symmetrySpanOperators_linearIndependent Q b hb hdual)]
  have hc := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m)))
  simpa only [Finset.univ_product_univ,Finset.card_univ,Fintype.card_fin,
    ← Fintype.card_subtype] using hc

/-- The package derives the radical bound, selects and reindexes the
basis, and constructs all required duals internally. -/
theorem exists_symmetrySpan_basis_family [PerfectField K] [Infinite K]
    (hQ : radical Q = ⊥) :
    ∃ b : Basis (Fin (Module.finrank K V)) K V,
      (∀ a, Q (b a) ≠ 0) ∧
      LinearIndependent K (fun p :
        {p : Fin (Module.finrank K V) × Fin (Module.finrank K V) // p.1 < p.2} =>
        symmetrySpanOperator Q (b p.1.1) (b p.1.2)) := by
  classical
  obtain ⟨b,hb,hrad⟩ := exists_anisotropic_basis Q hQ
    (polarRadical_finrank_le_one_of_perfect Q hQ)
  by_cases hp : polarRadical Q = ⊥
  · refine ⟨b,hb,symmetrySpanOperators_linearIndependent Q b hb ?_⟩
    intro a _
    exact exists_polar_dual_family Q b hb (Or.inl hp) a (Or.inl hp)
  · obtain ⟨r,hr⟩ := hrad hp
    let last : Fin (Module.finrank K V) := ⟨Module.finrank K V - 1,by have := r.isLt; omega⟩
    let E := Equiv.swap r last
    let b' := b.reindex E
    have hb' : ∀ a, Q (b' a) ≠ 0 := by
      intro a
      change Q ((b.reindex E) a) ≠ 0
      rw [Basis.reindex_apply]
      exact hb (E.symm a)
    have hlast : b' last = b r := by simp [b',E,Basis.reindex_apply]
    have hp' : polarRadical Q = K ∙ b' last := by rw [hlast]; exact hr
    refine ⟨b',hb',symmetrySpanOperators_linearIndependent Q b' hb' ?_⟩
    intro a ha
    have hne : a ≠ last := by
      obtain ⟨c,hc⟩ := ha
      intro he
      have hclt := c.isLt
      change a.val < c.val at hc
      have haval : a.val = Module.finrank K V - 1 := congrArg Fin.val he
      omega
    apply exists_polar_dual_family Q b' hb' (Or.inr ⟨last,hp'⟩) a
    right
    intro he
    exact basis_span_ne b' hne (he.symm.trans hp')

end LocalDensityMass.Quadratic
