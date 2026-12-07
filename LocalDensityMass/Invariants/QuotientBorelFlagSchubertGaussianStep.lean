import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertUnitMinors

/-! One field Gaussian pivot step in the same carrier.
The full compatible pivot induction and cell cover are not asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertGaussianStep
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {N : ℕ} (e : Basis (Fin N) k V) {I : Type} [Fintype I]

/-- The previous pivot coordinates in the same ambient basis. -/
def coordinates (ρ : I → Fin N) : V →ₗ[k] (I → k) where
  toFun x i := e.repr x (ρ i)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

/-- The next subspace has a nonzero vector killing all previous coordinate slots. -/
theorem kernel_vector (ρ : I → Fin N) (Q : Submodule k V)
    (hQ : Fintype.card I < finrank k Q) :
    ∃ v : V, v ∈ Q ∧ v ≠ 0 ∧ ∀ i, e.repr v (ρ i) = 0 := by
  let := Module.Finite.of_basis e
  let f := (coordinates e ρ).comp Q.subtype
  have hd := f.finrank_range_add_finrank_ker
  have hr : finrank k (LinearMap.range f) ≤ Fintype.card I := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hk : 0 < finrank k (LinearMap.ker f) := by omega
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp hk
  refine ⟨v.val.val,v.val.property,?_,?_⟩
  · intro hz
    apply hv
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  · intro i
    exact congrFun (show f v.val = 0 from v.property) i

/-- Normalize at the largest nonzero coordinate, without changing previous zeros. -/
theorem normalize_last (ρ : I → Fin N) (Q : Submodule k V) (x : V)
    (hx : x ∈ Q) (hn : x ≠ 0) (hρ : ∀ i, e.repr x (ρ i) = 0) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i, e.repr v (ρ i) = 0) ∧ (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i, ρ i ≠ j) := by
  classical
  have hs : (e.repr x).support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro hz
    apply hn
    exact e.repr.injective (hz.trans (map_zero e.repr).symm)
  let j := (e.repr x).support.max' hs
  have hj : e.repr x j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hs)
  let v := (e.repr x j)⁻¹ • x
  refine ⟨j,v,Q.smul_mem _ hx,?_,?_,?_,?_⟩
  · simp only [v,map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ hj
  · intro i; simp [v,hρ i]
  · intro i hi
    have hz : e.repr x i = 0 := by
      by_contra hn
      exact (not_le_of_gt hi) (Finset.le_max' (e.repr x).support i (Finsupp.mem_support_iff.mpr hn))
    simp [v,hz]
  · intro i he
    exact hj (he ▸ hρ i)

/-- Field pivot data from a strict rank excess; repeated old coordinate slots are allowed. -/
theorem normalized_kernel_vector (ρ : I → Fin N) (Q : Submodule k V)
    (hQ : Fintype.card I < finrank k Q) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i, e.repr v (ρ i) = 0) ∧ (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i, ρ i ≠ j) := by
  obtain ⟨x,hx,hn,hρ⟩ := kernel_vector e ρ Q hQ
  exact normalize_last e ρ Q x hx hn hρ

include e in
/-- A new vector across a rank-one extension spans the entire next subspace. -/
theorem span_step (P Q : Submodule k V) (hPQ : P ≤ Q)
    (hd : finrank k Q = finrank k P+1) (v : V) (hv : v ∈ Q) (hn : v ∉ P) :
    P ⊔ Submodule.span k {v} = Q := by
  let := Module.Finite.of_basis e
  apply Submodule.eq_of_le_of_finrank_eq
    (sup_le hPQ ((Submodule.span_singleton_le_iff_mem v Q).mpr hv))
  rw [Submodule.finrank_sup_span_singleton hn,hd]

/-- One Gaussian extension retains all OLD pivot zeros and gives exact whole subspace span. -/
theorem pivot_step (ρ : I → Fin N) (P Q : Submodule k V) (hPQ : P ≤ Q)
    (hP : finrank k P = Fintype.card I) (hQ : finrank k Q = finrank k P+1)
    (hinj : ∀ x ∈ P, (∀ i, e.repr x (ρ i) = 0) → x = 0) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i, e.repr v (ρ i) = 0) ∧ (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i, ρ i ≠ j) ∧ v ∉ P ∧ P ⊔ Submodule.span k {v} = Q := by
  obtain ⟨j,v,hv,hj,hρ,hl,hn⟩ := normalized_kernel_vector e ρ Q (by omega)
  have hnot : v ∉ P := by
    intro hp
    have hz := hinj v hp hρ
    have hh : (0 : k) = 1 := by simpa only [hz,map_zero,Finsupp.zero_apply] using hj
    exact zero_ne_one hh
  exact ⟨j,v,hv,hj,hρ,hl,hn,hnot,span_step e P Q hPQ hQ v hv hnot⟩

/-- Append the new literal pivot label while retaining every OLD coordinate slot. -/
def extend (ρ : I → Fin N) (j : Fin N) : I ⊕ Unit → Fin N := Sum.elim ρ (fun _ => j)

/-- Distinct old labels and the new unused pivot remain an injective finite labeling. -/
theorem extend_injective (ρ : I → Fin N) (j : Fin N)
    (hρ : Function.Injective ρ) (hj : ∀ i, ρ i ≠ j) : Function.Injective (extend ρ j) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (hρ h)
    | inr b => exact False.elim (hj a h)
  | inr a =>
    cases b with
    | inl b => exact False.elim (hj b h.symm)
    | inr b => exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- The new coordinate restriction is injective on the entire next subspace, ready for the next step. -/
theorem extend_coordinates_zero (ρ : I → Fin N) (j : Fin N)
    (P Q : Submodule k V) (v : V)
    (hinj : ∀ x ∈ P, (∀ i, e.repr x (ρ i) = 0) → x = 0)
    (hρ : ∀ i, e.repr v (ρ i) = 0) (hj : e.repr v j = 1)
    (hspan : P ⊔ Submodule.span k {v} = Q) :
    ∀ x ∈ Q, (∀ i, e.repr x (extend ρ j i) = 0) → x = 0 := by
  intro x hx hz
  rw [← hspan] at hx
  obtain ⟨p,hp,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  have hp0 : p = 0 := by
    apply hinj p hp
    intro i
    have hh := hz (Sum.inl i)
    simpa [extend,map_add,map_smul,hρ i] using hh
  have ha : a = 0 := by
    have hh := hz (Sum.inr ())
    simpa [extend,hp0,map_smul,hj] using hh
  simp [hp0,ha]

/-- The tensor-unit Iso retains the coordinates. -/
theorem lid_repr (z : k ⊗[k] V) (i : Fin N) :
    e.repr ((TensorProduct.lid k V) z) i = (e.baseChange k).repr z i := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul a v => simp [Basis.baseChange_repr_tmul,mul_comm]

/-- The OLD rational pivot graph is detected by its leading coordinates. -/
theorem graph_coordinates_zero (w : Equiv.Perm (Fin N)) (b : ℕ)
    (A : Matrix (SchubertPrefix.suffix N b) (SchubertPivot.column (n := N) b) k)
    (x : V) (hx : x ∈ SubspaceGraphChart.rationalGraphSubspace
      (SchubertNormalization.pivotBasis e w b) A)
    (hzero : ∀ i : SchubertPivot.column (n := N) b, e.repr x (w i.val) = 0) : x = 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hi (i : SchubertPivot.column (n := N) b) :
      ((SchubertNormalization.pivotBasis e w b).baseChange k).repr z (Sum.inl i) = 0 := by
    have h := SchubertNormalization.pivotBasis_repr e k w b z (Sum.inl i)
    change ((SchubertNormalization.pivotBasis e w b).baseChange k).repr z (Sum.inl i) = _ at h
    exact h.trans ((lid_repr e z (w i.val)).symm.trans (hzero i))
  have hh := (SubspaceGraphChart.mem_scalarGraph _ _ _ _).mp hz
  have hz0 : z = 0 := by
    apply ((SchubertNormalization.pivotBasis e w b).baseChange k).repr.injective
    ext i
    cases i with
    | inl i => simpa using hi i
    | inr i => simpa only [hi,mul_zero,Finset.sum_const_zero,map_zero,Finsupp.zero_apply] using hh i
  simp [hz0]

/-- The old receiving graph supplies its pivot injectivity internally for one rank-one step. -/
theorem graph_pivot_step (w : Equiv.Perm (Fin N)) (b : Fin (N+1))
    (A : Matrix (SchubertPrefix.suffix N b.val) (SchubertPivot.column (n := N) b.val) k)
    (Q : Submodule k V)
    (hPQ : SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w b.val) A ≤ Q)
    (hQ : finrank k Q = b.val+1) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i : SchubertPivot.column (n := N) b.val, e.repr v (w i.val) = 0) ∧
      (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i : SchubertPivot.column (n := N) b.val, w i.val ≠ j) ∧
      v ∉ SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w b.val) A ∧
      SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w b.val) A ⊔
        Submodule.span k {v} = Q := by
  have hP : finrank k (SubspaceGraphChart.rationalGraphSubspace (SchubertNormalization.pivotBasis e w b.val) A) =
      Fintype.card (SchubertPivot.column (n := N) b.val) := SubspaceGraphChart.rationalGraphSubspace_finrank _ _
  exact pivot_step e (fun i : SchubertPivot.column (n := N) b.val => w i.val) _ Q hPQ hP
    (by rw [hP,SchubertPivot.prefix_card b]; exact hQ) (graph_coordinates_zero e w b.val A)

/-- The first rank-one space has a normalized largest-coordinate generator. -/
theorem first_pivot (Q : Submodule k V) (hQ : finrank k Q = 1) :
    ∃ (j : Fin N) (v : V), v ∈ Q ∧ e.repr v j = 1 ∧
      (∀ i, j < i → e.repr v i = 0) ∧ Submodule.span k {v} = Q := by
  obtain ⟨j,v,hv,hj,_,hl,_⟩ := normalized_kernel_vector e (fun i : Fin 0 => Fin.elim0 i) Q (by simp [hQ])
  have hn : v ∉ (⊥ : Submodule k V) := by
    intro h
    have hz : v = 0 := h
    have hh : (0 : k) = 1 := by simpa only [hz,map_zero,Finsupp.zero_apply] using hj
    exact zero_ne_one hh
  exact ⟨j,v,hv,hj,hl,by simpa using span_step e ⊥ Q bot_le (by simp [hQ]) v hv hn⟩
end LocalDensityMass.SchubertGaussianStep

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertGaussianStep SchubertNormalization SubspaceGraphChart
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "bs" => (fun t : Fin s.length => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
local notation "P" => L.quotientFieldFlagRationalSubspace D m hm K s bs

/-- A rank-one extension of the flag supplies its new pivot internally.
The existing receiving graph equality is the explicit induction premise. -/
theorem quotientFieldFlagGaussian_step
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (t u : Fin s.length)
    (hstep : finrank K (s.get u) = finrank K (s.get t)+1)
    (M : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)))
      (SchubertPivot.column (n := N) (finrank K (s.get t))) K)
    (hgraph : P q t = rationalGraphSubspace (pivotBasis e w (finrank K (s.get t))) M) :
    ∃ (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
      v ∈ P q u ∧ e.repr v j = 1 ∧
      (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), e.repr v (w i.val) = 0) ∧
      (∀ i, j < i → e.repr v i = 0) ∧
      (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), w i.val ≠ j) ∧
      v ∉ P q t ∧ P q t ⊔ Submodule.span K {v} = P q u := by
  have hdim (i : Fin s.length) : finrank K (P q i) = finrank K (s.get i) :=
    L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q i
  have hmono := L.quotientFieldFlagRationalSubspace_monotone D m hm K s bs q
  have htu : t ≤ u := by
    by_contra hn
    have hh := Submodule.finrank_mono (hmono (le_of_lt (lt_of_not_ge hn)))
    rw [hdim u,hdim t] at hh
    omega
  have hb : finrank K (s.get t) ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get t)
  let b : Fin (N+1) := ⟨finrank K (s.get t),by omega⟩
  have hi := hmono htu
  rw [hgraph] at hi
  have h := graph_pivot_step e w b M (P q u) hi ((hdim u).trans hstep)
  simpa only [hgraph] using h

/-- Completeness supplies the next stage. No next-stage or incidence certificate is passed. -/
theorem quotientFieldFlagGaussian_next
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (t : Fin s.length) (hb : finrank K (s.get t) < N)
    (M : Matrix (SchubertPrefix.suffix N (finrank K (s.get t)))
      (SchubertPivot.column (n := N) (finrank K (s.get t))) K)
    (hgraph : P q t = rationalGraphSubspace (pivotBasis e w (finrank K (s.get t))) M) :
    ∃ u : Fin s.length, finrank K (s.get u) = finrank K (s.get t)+1 ∧
      ∃ (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
        v ∈ P q u ∧ e.repr v j = 1 ∧
        (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), e.repr v (w i.val) = 0) ∧
        (∀ i, j < i → e.repr v i = 0) ∧
        (∀ i : SchubertPivot.column (n := N) (finrank K (s.get t)), w i.val ≠ j) ∧
        v ∉ P q t ∧ P q t ⊔ Submodule.span K {v} = P q u := by
  obtain ⟨u,hu⟩ := hc ⟨finrank K (s.get t),hb⟩
  exact ⟨u,hu,L.quotientFieldFlagGaussian_step D m hm K e s q w t u hu M hgraph⟩

/-- An rank-one stage has an normalized first column. -/
theorem quotientFieldFlagGaussian_first
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) (ht : finrank K (s.get t) = 1) :
    ∃ (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
      v ∈ P q t ∧ e.repr v j = 1 ∧ (∀ i, j < i → e.repr v i = 0) ∧
        Submodule.span K {v} = P q t :=
  first_pivot e (P q t) ((L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q t).trans ht)

/-- Same chosen Borel supplies its reference basis, complete profile and first-stage pivot internally. -/
theorem quotientFieldBorelGaussian_first :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ q : L.quotientFieldFlagClass D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K)
        (X := SpecPoint), 0 < N →
        ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
          finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = 1 ∧
          ∃ (j : Fin N) (v : L.quotientFieldBorelLineIndex D m hm K → K),
            let Q := L.quotientFieldFlagRationalSubspace D m hm K
              (L.quotientFieldBorelChevalleyFlag D m hm K)
              (fun i => L.quotientFieldSubspaceGraphBasis D m hm K
                ((L.quotientFieldBorelChevalleyFlag D m hm K).get i)) q t
            v ∈ Q ∧ e.repr v j = 1 ∧ (∀ i, j < i → e.repr v i = 0) ∧ Submodule.span K {v} = Q := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  refine ⟨N,e,he,?_⟩
  intro q hn
  obtain ⟨t,ht⟩ := hc ⟨0,hn⟩
  exact ⟨t,ht,L.quotientFieldFlagGaussian_first D m hm K e _ q t ht⟩
end LocalDensityMass.BasedLattice
