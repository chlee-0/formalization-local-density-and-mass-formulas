import LocalDensityMass.Invariants.CylinderLabelRefinement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-! Coarse approximation of a prescribed finite Cho cylinder. -/

noncomputable section

open scoped BigOperators
open Set

namespace LocalDensityMass.Manuscript.Section07

/-- The number of fine labels in a coarse fibre that belong to the test set. -/
def cylinderFibreHits {P Q : Type*} (reduce : Q → P) (T : Set Q) (p : P) : ℕ :=
  Nat.card {x : Q // reduce x = p ∧ x ∈ T}

/-- The number of fine labels on which a test and a coarse pullback disagree. -/
def cylinderDisagreements {P Q : Type*} (reduce : Q → P) (T : Set Q) (S : Set P) : ℕ :=
  Nat.card {x : Q // ¬ (x ∈ T ↔ reduce x ∈ S)}

/-- The minimum error is obtained by choosing the smaller error independently
in each coarse fibre. Exact descent corresponds to the full and empty fibres. -/
theorem cylinderDisagreements_min {P Q : Type*} [Fintype P] [Fintype Q]
    (reduce : Q → P) (T : Set Q) (b : ℕ)
    (hcard : ∀ p, Nat.card {x : Q // reduce x = p} = b) :
    let hits := cylinderFibreHits reduce T
    let error := cylinderDisagreements reduce T
    let best := ∑ p : P, min (hits p) (b - hits p)
    (∀ S : Set P, T = reduce ⁻¹' S ↔
      (∀ p ∈ S, hits p = b) ∧ (∀ p ∉ S, hits p = 0)) ∧
    (∃ S : Set P, error S = best) ∧ ∀ S : Set P, best ≤ error S := by
  classical
  intro hits error best
  let fibre (p : P) := (Finset.univ : Finset Q).filter (fun x => reduce x = p)
  let selected (p : P) := (fibre p).filter (· ∈ T)
  let missed (S : Set P) := (Finset.univ : Finset Q).filter (fun x => ¬ (x ∈ T ↔ reduce x ∈ S))
  have hfibre (p : P) : (fibre p).card = b :=
    (Nat.subtype_card (fibre p) (fun x => by simp [fibre])).symm.trans (hcard p)
  have hselected (p : P) : (selected p).card = hits p :=
    (Nat.subtype_card (selected p) (fun x => by simp [selected, fibre])).symm
  have hmissed (S : Set P) : (missed S).card = error S :=
    (Nat.subtype_card (missed S) (fun x => by simp [missed])).symm
  have hsum (S : Set P) :
      error S = ∑ p : P, if p ∈ S then b - hits p else hits p := by
    rw [← hmissed, Finset.card_eq_sum_card_fiberwise
      (f := reduce) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ S
    · have hfilter : (missed S).filter (fun x => reduce x = p) = fibre p \ selected p := by
        ext x
        by_cases hx : reduce x = p
        · simp [missed, fibre, selected, hp, hx]
        · simp [missed, fibre, selected, hx]
      rw [ite_eq_left hp, hfilter, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hfibre, hselected]
    · have hfilter : (missed S).filter (fun x => reduce x = p) = selected p := by
        ext x
        by_cases hx : reduce x = p
        · simp [missed, fibre, selected, hp, hx]
        · simp [missed, fibre, selected, hx]
      rw [ite_eq_right hp, hfilter, hselected]
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · intro heq
      constructor
      · intro p hp
        have hs : selected p = fibre p := Finset.filter_eq_self.mpr (by
          intro x hx
          have hxp : reduce x = p := (Finset.mem_filter.mp hx).2
          rw [heq]
          change reduce x ∈ S
          rwa [hxp])
        rw [← hselected, hs, hfibre]
      · intro p hp
        have hs : selected p = ∅ := Finset.filter_eq_empty_iff.mpr (by
          intro x hx
          have hxp : reduce x = p := (Finset.mem_filter.mp hx).2
          rw [heq]
          change reduce x ∉ S
          rwa [hxp])
        rw [← hselected, hs, Finset.card_empty]
    · rintro ⟨hfull, hempty⟩
      ext x
      have hx : x ∈ fibre (reduce x) := by simp [fibre]
      by_cases hp : reduce x ∈ S
      · have hs : selected (reduce x) = fibre (reduce x) :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [hfibre, hselected, hfull _ hp])
        exact ⟨fun _ => hp, fun _ => (Finset.mem_filter.mp (hs.symm ▸ hx)).2⟩
      · have hs : selected (reduce x) = ∅ :=
          Finset.card_eq_zero.mp ((hselected _).trans (hempty _ hp))
        exact ⟨fun hxT => False.elim (Finset.notMem_empty x (hs ▸ Finset.mem_filter.mpr ⟨hx, hxT⟩)),
          fun hp' => False.elim (hp hp')⟩
  · let S : Set P := {p | b - hits p ≤ hits p}
    refine ⟨S, (hsum S).trans ?_⟩
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ S
    · exact (ite_eq_left hp).trans (min_eq_right hp).symm
    · exact (ite_eq_right hp).trans (min_eq_left (le_of_lt (lt_of_not_ge hp))).symm
  · intro S
    rw [hsum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp]
      exact min_le_right _ _
    · rw [ite_eq_right hp]
      exact min_le_left _ _

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- On a prescribed first-residue branch, a fine Cho cylinder descends to a
coarser depth exactly when its selected labels fill or avoid each coarse fibre.
The least normalized disagreement weight is attained. -/
theorem density_Cylinder_coarseApproximation
    (z : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1)
    (j r : ℕ) (h : j ≤ r) :
    let B := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let Q (k : ℕ) := B →ₐ[A] R (k + 1)
    let branch (k : ℕ) : Set (Q k) := {p | (s 1 (k + 1) (Nat.succ_pos k)).comp p = z}
    let P (k : ℕ) := ↥(branch k)
    let X := {x : B →ₐ[A] A // (red 1).comp x = z}
    let rho (k : ℕ) (x : X) : Q k := (red (k + 1)).comp x.val
    let tau (p : Q r) : Q j := (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp p
    ∃ reduce : P r → P j, (∀ p, (reduce p).val = tau p.val) ∧
      ∀ T : Set (P r),
        let d := n * (n - 1) / 2
        let b := Nat.card κ ^ ((r - j) * d)
        let hits := cylinderFibreHits reduce T
        let error (S : Set (P j)) : ℝ :=
          (cylinderDisagreements reduce T S : ℝ) / (Nat.card κ : ℝ) ^ ((r + 1) * d)
        letI : Finite (Q j) := L.density_Point_finite D (j + 1)
        letI : Finite (Q r) := L.density_Point_finite D (r + 1)
        letI : Fintype (P j) := Fintype.ofFinite _
        letI : Fintype (P r) := Fintype.ofFinite _
        let best : ℝ :=
          (↑(∑ p : P j, min (hits p) (b - hits p)) : ℝ) / (Nat.card κ : ℝ) ^ ((r + 1) * d)
        let exactAt (S : Set (P j)) := rho j ⁻¹' (Subtype.val '' S) = rho r ⁻¹' (Subtype.val '' T)
        (∀ S : Set (P j), exactAt S ↔ (∀ p ∈ S, hits p = b) ∧ (∀ p ∉ S, hits p = 0)) ∧
        ((∃! S : Set (P j), exactAt S) ↔ ∀ p, hits p = 0 ∨ hits p = b) ∧
        ((∃ S : Set (P j), error S = best) ∧ ∀ S : Set (P j), best ≤ error S) ∧
        (∀ (S : Set (P j)) (a : P r → X), (∀ p, rho r (a p) = p.val) →
          let U : Set X := {x | ¬ (rho r x ∈ Subtype.val '' T ↔ rho j x ∈ Subtype.val '' S)}
          (∑ p : P r, U.indicator (fun _ => (1 : ℝ)) (a p)) /
            (Nat.card κ : ℝ) ^ ((r + 1) * d) = error S) := by
  classical
  intro B R s red Q branch P X rho tau
  have hcompat : (s 1 (j + 1) (Nat.succ_pos j)).comp (s (j + 1) (r + 1) (Nat.succ_le_succ h)) =
      s 1 (r + 1) (Nat.succ_pos r) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have mem_coarse (p : Q r) (hp : p ∈ branch r) : tau p ∈ branch j := by
    change (s 1 (j + 1) (Nat.succ_pos j)).comp
      ((s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp p) = z
    rw [← AlgHom.comp_assoc, hcompat]
    exact hp
  let reduce (p : P r) : P j := ⟨tau p.val, mem_coarse p.val p.property⟩
  refine ⟨reduce, fun _ => rfl, ?_⟩
  intro T d b hits error best exactAt
  let : Finite (Q j) := L.density_Point_finite D (j + 1)
  let : Finite (Q r) := L.density_Point_finite D (r + 1)
  let : Fintype (P j) := Fintype.ofFinite _
  let : Fintype (P r) := Fintype.ofFinite _
  have hcard (p : P j) : Nat.card {x : P r // reduce x = p} = b := by
    have belongs (x : Q r) (hx : tau x = p.val) : x ∈ branch r := by
      change (s 1 (r + 1) (Nat.succ_pos r)).comp x = z
      rw [← hcompat, AlgHom.comp_assoc]
      exact congrArg (fun t => (s 1 (j + 1) (Nat.succ_pos j)).comp t) hx |>.trans p.property
    let e : {x : P r // reduce x = p} ≃ {x : Q r // tau x = p.val} :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x.val, belongs x.val x.property⟩, Subtype.ext x.property⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext rfl }
    refine (Nat.card_congr e).trans ?_
    have hc := L.density_PointFiber_card D (j + 1) (r + 1)
      (Nat.succ_pos j) (Nat.succ_le_succ h) p.val
    simpa only [Nat.succ_sub_succ_eq_sub, b, d] using hc
  obtain ⟨hExact, ⟨S₀, hBest⟩, hLower⟩ := cylinderDisagreements_min reduce T b hcard
  have hExactAt (S : Set (P j)) : exactAt S ↔
      (∀ p ∈ S, hits p = b) ∧ (∀ p ∉ S, hits p = 0) := by
    have hSupport : Subtype.val '' T ⊆ branch r := by
      rintro _ ⟨p, _, rfl⟩
      exact p.property
    have hRefine := (L.density_Cylinder_labelRefinement D m hm z).2.2
      j r h (Subtype.val '' S) (Subtype.val '' T) hSupport
    have hLabels : Subtype.val '' T = branch r ∩ tau ⁻¹' (Subtype.val '' S) ↔ T = reduce ⁻¹' S := by
      constructor
      · intro heq
        ext p
        have hp := Set.ext_iff.mp heq p.val
        simpa [Set.mem_inter_iff, Set.mem_preimage, p.property, ← show (reduce p).val = tau p.val from rfl,
          Subtype.val_injective.mem_set_image] using hp
      · intro heq
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [heq] at hx
          exact ⟨x.property, ⟨reduce x, hx, rfl⟩⟩
        · rintro ⟨hp, y, hy, hyx⟩
          refine ⟨⟨p, hp⟩, ?_, rfl⟩
          rw [heq]
          change reduce ⟨p, hp⟩ ∈ S
          rwa [← (Subtype.ext hyx : y = reduce ⟨p, hp⟩)]
    exact hRefine.trans (hLabels.trans (hExact S))
  refine ⟨hExactAt, ?_, ⟨⟨S₀, ?_⟩, ?_⟩, ?_⟩
  · constructor
    · rintro ⟨S, hS, _⟩ p
      obtain ⟨hFull, hEmpty⟩ := (hExactAt S).mp hS
      by_cases hp : p ∈ S
      · exact Or.inr (hFull p hp)
      · exact Or.inl (hEmpty p hp)
    · intro hBinary
      let S : Set (P j) := {p | hits p = b}
      have hzero (p : P j) (hp : p ∉ S) : hits p = 0 :=
        (hBinary p).resolve_right hp
      refine ⟨S, (hExactAt S).mpr ⟨fun _ hp => hp, hzero⟩, ?_⟩
      intro U hU
      obtain ⟨hFull, hEmpty⟩ := (hExactAt U).mp hU
      ext p
      refine ⟨hFull p, fun hSame => ?_⟩
      by_contra hp
      have hb : b ≠ 0 := pow_ne_zero _ (Nat.card_pos (α := κ)).ne'
      exact hb (hSame.symm.trans (hEmpty p hp))
  · change (cylinderDisagreements reduce T S₀ : ℝ) / _ = best
    rw [hBest]
  · intro S
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hLower S))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro S a ha U
    have hQuot : (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp (red (r + 1)) = red (j + 1) :=
      AlgHom.ext fun _ => rfl
    have hRho (x : X) : tau (rho r x) = rho j x := by
      change (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp ((red (r + 1)).comp x.val) =
        (red (j + 1)).comp x.val
      rw [← AlgHom.comp_assoc, hQuot]
    have hCoarse (p : P r) : rho j (a p) = (reduce p).val := by
      rw [← hRho, ha]
    let bad : Finset (P r) := Finset.univ.filter (fun p => ¬ (p ∈ T ↔ reduce p ∈ S))
    have hBad (p : P r) : a p ∈ U ↔ p ∈ bad := by
      change ¬ (rho r (a p) ∈ Subtype.val '' T ↔ rho j (a p) ∈ Subtype.val '' S) ↔ _
      rw [ha, hCoarse]
      simp [bad, Subtype.val_injective.mem_set_image]
    have hIndicator (p : P r) : U.indicator (fun _ => (1 : ℝ)) (a p) =
        (if p ∈ bad then 1 else 0) := by
      simp only [Set.indicator, hBad]
    have hCard : bad.card = cylinderDisagreements reduce T S :=
      (Nat.subtype_card bad (fun p => by simp [bad])).symm
    change (∑ p : P r, U.indicator (fun _ => (1 : ℝ)) (a p)) /
      (Nat.card κ : ℝ) ^ ((r + 1) * d) =
      (cylinderDisagreements reduce T S : ℝ) / (Nat.card κ : ℝ) ^ ((r + 1) * d)
    simp_rw [hIndicator]
    rw [Finset.sum_ite_mem_eq, ← hCard]
    simp

end LocalDensityMass.BasedLattice
