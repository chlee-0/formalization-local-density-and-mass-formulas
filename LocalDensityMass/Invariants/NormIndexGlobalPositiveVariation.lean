import LocalDensityMass.Invariants.NormIndexGapTelescoping
import LocalDensityMass.Invariants.NormIndexInitialSegment
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals

/-! The global positive-increment identity in `thm:volume-exponent`.
The gap exponents, initial segment and support endpoints come from the
same lattice. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

private def scalePairs (S : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (S.product S).filter (fun g => g.1 < g.2 ∧
    ∀ t ∈ S, g.1 < t → t < g.2 → False)

private theorem mem_scalePairs (S : Finset ℕ) (r s : ℕ) :
    (r,s) ∈ scalePairs S ↔ r ∈ S ∧ s ∈ S ∧ r < s ∧
      ∀ t ∈ S, r < t → t < s → False := by
  classical
  simp only [scalePairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  tauto

private theorem pairs_insert_max (S : Finset ℕ) (x : ℕ)
    (hx : ∀ j ∈ S, j < x) (hS : S.Nonempty) :
    scalePairs (insert x S) = insert (S.max' hS, x) (scalePairs S) := by
  classical
  let r := S.max' hS
  have hr : r ∈ S := Finset.max'_mem S hS
  have hrx : r < x := hx r hr
  ext g
  rcases g with ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨hu,hv,huv,hno⟩ := (mem_scalePairs (insert x S) u v).mp h
    rcases Finset.mem_insert.mp hv with hv | hv
    · subst v
      have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left (by omega)
      have hur : u ≤ r := Finset.le_max' S u huS
      have hue : u = r := by
        by_contra hne
        exact hno r (Finset.mem_insert_of_mem hr) (by omega) hrx
      subst u
      exact Finset.mem_insert_self _ _
    · have hvx : v < x := hx v hv
      have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left (by omega)
      exact Finset.mem_insert_of_mem ((mem_scalePairs S u v).mpr
        ⟨huS,hv,huv,fun t ht => hno t (Finset.mem_insert_of_mem ht)⟩)
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · have hu : u = r := congrArg Prod.fst he
      have hv : v = x := congrArg Prod.snd he
      subst u
      subst v
      apply (mem_scalePairs (insert x S) r x).mpr
      refine ⟨Finset.mem_insert_of_mem hr, Finset.mem_insert_self _ _, hrx, ?_⟩
      intro t ht hrt htx
      rcases Finset.mem_insert.mp ht with rfl | ht
      · omega
      · have htr : t ≤ r := Finset.le_max' S t ht
        omega
    · obtain ⟨hu,hv,huv,hno⟩ := (mem_scalePairs S u v).mp h
      apply (mem_scalePairs (insert x S) u v).mpr
      refine ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, huv, ?_⟩
      intro t ht hut htv
      rcases Finset.mem_insert.mp ht with rfl | ht
      · have hvx := hx v hv
        omega
      · exact hno t ht hut htv

/-- Appending the greatest support element appends exactly one final gap.
The initial relation and every gap relation are discharged by the public application. -/
private theorem support_chain_sum (S : Finset ℕ) (a B : ℕ → ℕ) (c : ℕ × ℕ → ℕ) :
    S.Nonempty →
    (∀ r ∈ S, (∀ j ∈ S, r ≤ j) → B r = a r) →
    (∀ r s, (r,s) ∈ scalePairs S → c (r,s) + B s = a s + B r) →
    B (S.sup id) + (∑ g ∈ scalePairs S, c g) = ∑ j ∈ S, a j := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hx ih =>
    intro _ hinit hgap
    have hn : x ∉ S := fun h => (lt_irrefl x) (hx x h)
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have h0 := hinit x (by simp) (by simp)
      have hp : scalePairs ({x} : Finset ℕ) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨u,v⟩ h
        obtain ⟨hu,hv,huv,_⟩ := (mem_scalePairs {x} u v).mp h
        simp only [Finset.mem_singleton] at hu hv
        omega
      simpa [hp] using h0
    · let r := S.max' hS
      have hr : r ∈ S := Finset.max'_mem S hS
      have hpairs := pairs_insert_max S x hx hS
      have hsupS : S.sup id = r := by
        apply le_antisymm
        · exact Finset.sup_le fun j hj => Finset.le_max' S j hj
        · exact Finset.le_sup (f := id) hr
      have hsup : (insert x S).sup id = x := by
        apply le_antisymm
        · apply Finset.sup_le
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact (hx j hj).le
        · exact Finset.le_sup (f := id) (Finset.mem_insert_self x S)
      have hsmall := ih hS
        (fun u hu hmin => hinit u (Finset.mem_insert_of_mem hu) (by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (hx u hu).le
          · exact hmin v hv))
        (fun u v huv => hgap u v (by
          rw [hpairs]
          exact Finset.mem_insert_of_mem huv))
      have hlast := hgap r x (by rw [hpairs]; exact Finset.mem_insert_self _ _)
      have hnot : (r,x) ∉ scalePairs S := by
        intro h
        exact hn ((mem_scalePairs S r x).mp h).2.1
      rw [hsupS] at hsmall
      rw [hsup, hpairs, Finset.sum_insert hnot, Finset.sum_insert hn]
      omega

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The global positive-increment formula, additively rearranged to
avoid truncated subtraction. Each gap exponent is obtained internally. -/
theorem normCongruenceIndex_global_positive_variation :
    ∃ f : (ℕ × ℕ) → ℕ,
      (∀ g ∈ L.jordanGaps D,
        L.fundamentalGapValue D g.1 g.2 = ((f g : ℤ) : WithTop ℤ)) ∧
      (L.normCongruenceIndex D 0).toNat +
        (∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
          ((L.normCongruenceIndex D (i+1)).toNat -
            (L.normCongruenceIndex D i).toNat)) +
        (∑ g ∈ L.jordanGaps D, (D.ramificationIndex - f g / 2)) =
          ∑ j ∈ L.jordanScales D, (L.normCongruenceIndex D j).toNat := by
  classical
  let S := L.jordanScales D
  let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
  let p : ℕ → ℕ := fun i => a (i+1) - a i
  let B : ℕ → ℕ := fun t => a 0 + ∑ i ∈ Finset.range t, p i
  let f : (ℕ × ℕ) → ℕ := fun g =>
    if hg : g ∈ L.jordanGaps D then
      Classical.choose (L.normCongruenceIndex_gap_positive_variation D
        ((L.mem_jordanGaps D g.1 g.2).mp hg)) else 0
  let c : ℕ × ℕ → ℕ := fun g => D.ramificationIndex - f g / 2
  have hf (g : ℕ × ℕ) (hg : g ∈ L.jordanGaps D) :
      L.fundamentalGapValue D g.1 g.2 = ((f g : ℤ) : WithTop ℤ) ∧
        c g + (∑ i ∈ Finset.Ico g.1 g.2, p i) = a g.2 := by
    have h := Classical.choose_spec (L.normCongruenceIndex_gap_positive_variation D
      ((L.mem_jordanGaps D g.1 g.2).mp hg))
    simpa only [f, c, dif_pos hg, a, p] using h
  have hS : S.Nonempty := by
    let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
    obtain ⟨j⟩ := J.decomposition.index_nonempty
    exact ⟨J.scale j, L.scale_mem_jordanScales D j⟩
  have hfirst : L.leastJordanScale D ∈ S := by
    change S.min' hS ∈ S
    exact Finset.min'_mem S hS
  have hinit : ∀ r ∈ S, (∀ j ∈ S, r ≤ j) → B r = a r := by
    intro r hr hle
    have heq : r = L.leastJordanScale D := by
      apply le_antisymm (hle _ hfirst)
      change S.min' hS ≤ r
      exact Finset.min'_le S r hr
    subst r
    simpa only [B, p, a, Nat.Ico_zero_eq_range] using
      (L.normCongruenceIndex_initial_positive_variation D)
  have hG : scalePairs S = L.jordanGaps D := by
    ext g
    simp only [scalePairs, S, jordanGaps, Finset.mem_filter,
      Finset.product_eq_sprod, Finset.mem_product]
  have hs : S.sup id = L.jordanScaleBound D.uniformizer D.uniformizer_irreducible := by
    let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
    change (Finset.univ.image J.scale).sup id = Finset.univ.sup J.scale
    simp only [Finset.sup_image, Function.comp_def, id_eq]
  have hgap : ∀ r s, (r,s) ∈ scalePairs S → c (r,s) + B s = a s + B r := by
    intro r s hrs
    rw [hG] at hrs
    have hrel := (L.mem_jordanGaps D r s).mp hrs
    have hval := (hf (r,s) hrs).2
    change c (r,s) + (∑ i ∈ Finset.Ico r s, p i) = a s at hval
    have hsplit := Finset.sum_range_add_sum_Ico p hrel.2.2.1.le
    dsimp only [B]
    omega
  refine ⟨f, fun g hg => (hf g hg).1, ?_⟩
  have h := support_chain_sum S a B c hS hinit hgap
  rw [hs, hG] at h
  simpa only [B, p, a, c, S] using h

end LocalDensityMass.BasedLattice
