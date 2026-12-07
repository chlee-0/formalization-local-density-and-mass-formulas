import LocalDensityMass.Lattice.JordanEndpoints
import LocalDensityMass.Invariants.NormIndexInitialPositiveSum
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact finite support/gap partitions before the valley theorem. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass

private def pointGaps (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun p => p.1 < p.2 ∧
    ∀ t ∈ S, p.1 < t → t < p.2 → False)

private theorem mem_pointGaps (S : Finset ℕ) (r s : ℕ) :
    (r,s) ∈ pointGaps S ↔ r ∈ S ∧ s ∈ S ∧ r < s ∧
      ∀ t ∈ S, r < t → t < s → False := by
  simp only [pointGaps,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product]
  tauto

private theorem pointGaps_insert_of_max (S : Finset ℕ) (a : ℕ)
    (ha : ∀ x ∈ S, x < a) (hS : S.Nonempty) :
    pointGaps (insert a S) = insert (S.max' hS,a) (pointGaps S) := by
  classical
  let b := S.max' hS
  have hb : b ∈ S := Finset.max'_mem S hS
  change pointGaps (insert a S) = insert (b,a) (pointGaps S)
  ext p
  rcases p with ⟨r,s⟩
  constructor
  · intro h
    obtain ⟨hr,hs,hrs,hno⟩ := (mem_pointGaps _ _ _).mp h
    have hrS : r ∈ S := by
      rcases Finset.mem_insert.mp hr with hra | hrS
      · have hsa : s ≤ a := by
          rcases Finset.mem_insert.mp hs with hsa | hsS
          · exact hsa.le
          · exact (ha s hsS).le
        omega
      · exact hrS
    by_cases hsa : s = a
    · subst s
      have hrb : r ≤ b := Finset.le_max' S r hrS
      have hbr : b ≤ r := by
        by_contra h
        have hrb' : r < b := by omega
        exact hno b (Finset.mem_insert_of_mem hb) hrb' (ha b hb)
      have he : r = b := le_antisymm hrb hbr
      apply Finset.mem_insert.mpr
      left
      exact Prod.ext he rfl
    · have hsS : s ∈ S := (Finset.mem_insert.mp hs).resolve_left hsa
      apply Finset.mem_insert.mpr
      right
      apply (mem_pointGaps _ _ _).mpr
      exact ⟨hrS,hsS,hrs,fun t ht hrt hts =>
        hno t (Finset.mem_insert_of_mem ht) hrt hts⟩
  · intro h
    rcases Finset.mem_insert.mp h with hp | hold
    · have hr := congrArg Prod.fst hp
      have hs := congrArg Prod.snd hp
      dsimp only at hr hs
      subst r
      subst s
      apply (mem_pointGaps _ _ _).mpr
      refine ⟨Finset.mem_insert_of_mem hb,Finset.mem_insert_self _ _,ha b hb,?_⟩
      intro t ht hbt hta
      rcases Finset.mem_insert.mp ht with hta' | htS
      · omega
      · have htb : t ≤ b := Finset.le_max' S t htS
        omega
    · obtain ⟨hr,hs,hrs,hno⟩ := (mem_pointGaps _ _ _).mp hold
      apply (mem_pointGaps _ _ _).mpr
      refine ⟨Finset.mem_insert_of_mem hr,Finset.mem_insert_of_mem hs,hrs,?_⟩
      intro t ht hrt hts
      rcases Finset.mem_insert.mp ht with hta | htS
      · have hsa := ha s hs
        omega
      · exact hno t htS hrt hts

private theorem extrema_insert_of_max (S : Finset ℕ) (a : ℕ)
    (ha : ∀ x ∈ S, x < a) (hS : S.Nonempty) (H : (insert a S).Nonempty) :
    (insert a S).max' H = a ∧ (insert a S).min' H = S.min' hS := by
  constructor
  · apply (Finset.max'_eq_iff (insert a S) H a).mpr
    refine ⟨Finset.mem_insert_self _ _,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hxS
    · exact hxa.le
    · exact (ha x hxS).le
  · apply (Finset.min'_eq_iff (insert a S) H (S.min' hS)).mpr
    refine ⟨Finset.mem_insert_of_mem (Finset.min'_mem S hS),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hxS
    · have h := ha (S.min' hS) (Finset.min'_mem S hS)
      omega
    · exact Finset.min'_le S x hxS

private theorem finite_point_gap_partition (p : ℕ → ℤ) (S : Finset ℕ) :
    ∀ hS : S.Nonempty,
      (∑ i ∈ Finset.range (S.max' hS),p i) =
        (∑ i ∈ Finset.range (S.min' hS),p i)+
          ∑ g ∈ pointGaps S,∑ i ∈ Finset.Ico g.1 g.2,p i := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro hS
    obtain ⟨x,hx⟩ := hS
    simp at hx
  | @insert a S ha ih =>
    intro H
    by_cases hS : S.Nonempty
    · obtain ⟨hmax,hmin⟩ := extrema_insert_of_max S a ha hS H
      have hnot : a ∉ S := fun h => (lt_irrefl a) (ha a h)
      have hgapnot : (S.max' hS,a) ∉ pointGaps S := by
        intro h
        exact hnot ((mem_pointGaps _ _ _).mp h).2.1
      rw [hmax,hmin,pointGaps_insert_of_max S a ha hS,Finset.sum_insert hgapnot]
      have hsplit := Finset.sum_range_add_sum_Ico p (ha (S.max' hS) (Finset.max'_mem S hS)).le
      rw [ih hS] at hsplit
      dsimp only
      omega
    · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp [pointGaps,Finset.filter_singleton]

private theorem finite_point_right_endpoints (p : ℕ → ℤ) (S : Finset ℕ) :
    ∀ hS : S.Nonempty,
      p (S.min' hS)+(∑ g ∈ pointGaps S,p g.2) = ∑ s ∈ S,p s := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro hS
    obtain ⟨x,hx⟩ := hS
    simp at hx
  | @insert a S ha ih =>
    intro H
    by_cases hS : S.Nonempty
    · obtain ⟨hmax,hmin⟩ := extrema_insert_of_max S a ha hS H
      have hnot : a ∉ S := fun h => (lt_irrefl a) (ha a h)
      have hgapnot : (S.max' hS,a) ∉ pointGaps S := by
        intro h
        exact hnot ((mem_pointGaps _ _ _).mp h).2.1
      rw [hmin,pointGaps_insert_of_max S a ha hS,Finset.sum_insert hgapnot,
        Finset.sum_insert hnot]
      have h := ih hS
      dsimp only
      omega
    · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp [pointGaps,Finset.filter_singleton]
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The positive-increment sum splits into its initial prefix and every
consecutive Jordan gap, with all bounds supplied by the support. -/
theorem normIndex_positive_sum_partition :
    (∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
      (((L.normCongruenceIndex D (i+1)).toNat-
        (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) =
    (∑ i ∈ Finset.range (L.firstJordanScale D),
      (((L.normCongruenceIndex D (i+1)).toNat-
        (L.normCongruenceIndex D i).toNat:ℕ):ℤ))+
    ∑ g ∈ L.jordanGaps D,∑ i ∈ Finset.Ico g.1 g.2,
      (((L.normCongruenceIndex D (i+1)).toNat-
        (L.normCongruenceIndex D i).toNat:ℕ):ℤ) := by
  classical
  let S := L.jordanScales D
  let t := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let p : ℕ → ℤ := fun i =>
    ((L.normCongruenceIndex D (i+1)).toNat-(L.normCongruenceIndex D i).toNat:ℕ)
  have ht : t ∈ S := L.jordanScaleBound_mem D
  let hS : S.Nonempty := ⟨t,ht⟩
  have hmax : t = S.max' hS := L.jordanScaleBound_eq_max D
  have hmin : L.firstJordanScale D = S.min' hS := rfl
  have h := finite_point_gap_partition p S hS
  rw [← hmax,← hmin] at h
  simpa only [S,p,jordanGaps,pointGaps] using h

/-- First lambda plus all right gap endpoints counts each
occurring-scale norm index exactly once. -/
theorem normIndex_gap_right_endpoints :
    ((L.normCongruenceIndex D (L.firstJordanScale D)).toNat:ℤ)+
      (∑ g ∈ L.jordanGaps D,((L.normCongruenceIndex D g.2).toNat:ℤ)) =
    ∑ s ∈ L.jordanScales D,((L.normCongruenceIndex D s).toNat:ℤ) := by
  classical
  let S := L.jordanScales D
  let t := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let p : ℕ → ℤ := fun i => (L.normCongruenceIndex D i).toNat
  have ht : t ∈ S := L.jordanScaleBound_mem D
  let hS : S.Nonempty := ⟨t,ht⟩
  have hmin : L.firstJordanScale D = S.min' hS := rfl
  have h := finite_point_right_endpoints p S hS
  rw [← hmin] at h
  simpa only [S,p,jordanGaps,pointGaps] using h
end LocalDensityMass.BasedLattice
