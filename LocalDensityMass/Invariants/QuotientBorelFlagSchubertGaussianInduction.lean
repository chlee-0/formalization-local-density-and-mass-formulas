import LocalDensityMass.Invariants.QuotientBorelFlagSchubertGaussianGraph

/-! Compatible Gaussian columns in the same field flag.
Each extension retains the earlier vectors and all earlier prefix spans.
Cell cover and successive strata are separate obligations. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertGaussianInduction
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {N : ℕ} (e : Basis (Fin N) k V)

/-- The span of the earlier columns in the carrier. -/
def prefixSpan (f : Fin N → V) (a : ℕ) : Submodule k V :=
  Submodule.span k {x | ∃ i : Fin N, i.val < a ∧ f i = x}

theorem prefixSpan_zero (f : Fin N → V) : prefixSpan (k := k) f 0 = ⊥ := by
  simp [prefixSpan]

/-- Appending a vector changes no earlier column or earlier prefix span. -/
theorem prefixSpan_update_old (f : Fin N → V) (r : ℕ) (hr : r < N) (v : V)
    (a : ℕ) (ha : a ≤ r) :
    prefixSpan (k := k) (Function.update f ⟨r,hr⟩ v) a = prefixSpan f a := by
  apply congrArg (Submodule.span k)
  ext x
  have hu (i : Fin N) (hi : i.val < a) : Function.update f ⟨r,hr⟩ v i = f i := by
    apply Function.update_of_ne
    intro h
    have hh : i.val = r := congrArg Fin.val h
    omega
  constructor <;> rintro ⟨i,hi,hx⟩ <;> exact ⟨i,hi,by simpa only [hu i hi] using hx⟩

/-- The next literal prefix span is exactly the previous whole span plus the new vector. -/
theorem prefixSpan_update_next (f : Fin N → V) (r : ℕ) (hr : r < N) (v : V) :
    prefixSpan (k := k) (Function.update f ⟨r,hr⟩ v) (r+1) =
      prefixSpan f r ⊔ Submodule.span k {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    by_cases hir : i.val < r
    · have hn : i ≠ ⟨r,hr⟩ := by
        intro h
        have hh : i.val = r := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hn]
      exact (show prefixSpan (k := k) f r ≤ prefixSpan f r ⊔ Submodule.span k {v} from le_sup_left)
        (Submodule.subset_span ⟨i,hir,rfl⟩)
    · have he : i = ⟨r,hr⟩ := by apply Fin.ext; change i.val = r; omega
      subst i
      rw [Function.update_self]
      exact (show Submodule.span k {v} ≤ prefixSpan f r ⊔ Submodule.span k {v} from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton v))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨i,hi,rfl⟩
      have hn : i ≠ ⟨r,hr⟩ := by
        intro h
        have hh : i.val = r := congrArg Fin.val h
        omega
      exact Submodule.subset_span ⟨i,by omega,Function.update_of_ne hn v f⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Submodule.subset_span ⟨⟨r,hr⟩,by simp,Function.update_self _ _ _⟩

/-- Finite induction retains all columns, all earlier prefix spans and pivot normalization. -/
theorem columns (P : ℕ → Submodule k V) (hmono : Monotone P)
    (hdim : ∀ a, a ≤ N → finrank k (P a) = a) (r : ℕ) (hr : r ≤ N) :
    ∃ (w : Equiv.Perm (Fin N)) (f : Fin N → V),
      (∀ a, a ≤ r → prefixSpan (k := k) f a = P a) ∧
      (∀ j : Fin N, j.val < r →
        e.repr (f j) (w j) = 1 ∧
        (∀ i : Fin N, i < j → e.repr (f j) (w i) = 0) ∧
        (∀ i : Fin N, w j < i → e.repr (f j) i = 0)) ∧
      (∀ x ∈ P r, (∀ i : Fin N, i.val < r → e.repr x (w i) = 0) → x = 0) := by
  let := Module.Finite.of_basis e
  induction r with
  | zero =>
    have h0 : P 0 = ⊥ := Submodule.finrank_eq_zero.mp (hdim 0 (by omega))
    refine ⟨Equiv.refl _,fun _ => 0,?_,?_,?_⟩
    · intro a ha
      have he : a = 0 := by omega
      subst a
      rw [prefixSpan_zero,h0]
    · intro j hj
      omega
    · intro x hx _
      have hz : x ∈ (⊥ : Submodule k V) := h0 ▸ hx
      exact hz
  | succ r ih =>
    have hrN : r < N := by omega
    obtain ⟨w,f,hsp,hcol,hinj⟩ := ih (by omega)
    have hdet : ∀ x ∈ P r, (∀ i : SchubertPivot.column (n := N) r,
        e.repr x (w i.val) = 0) → x = 0 := by
      intro x hx hz
      exact hinj x hx (fun i hi => hz ⟨i,hi⟩)
    have hd : finrank k (P r) = Fintype.card (SchubertPivot.column (n := N) r) := by
      rw [SchubertPivot.prefix_card ⟨r,by omega⟩,hdim r (by omega)]
    obtain ⟨j,v,hv,hu,hz,hl,hn,_,hs⟩ := SchubertGaussianStep.pivot_step e
      (fun i : SchubertPivot.column (n := N) r => w i.val) (P r) (P (r+1))
      (hmono (by omega)) hd (by rw [hdim (r+1) hr,hdim r (by omega)]) hdet
    let w' := SchubertGaussianGraph.appendPermutation w r hrN j
    let f' := Function.update f ⟨r,hrN⟩ v
    have hw (i : Fin N) (hi : i.val < r) : w' i = w i :=
      SchubertGaussianGraph.appendPermutation_old w r hrN j hn i hi
    have hwnew : w' ⟨r,hrN⟩ = j := SchubertGaussianGraph.appendPermutation_new w r hrN j
    have hf (i : Fin N) (hi : i.val < r) : f' i = f i := by
      apply Function.update_of_ne
      intro h
      have hh : i.val = r := congrArg Fin.val h
      omega
    have hfnew : f' ⟨r,hrN⟩ = v := Function.update_self _ _ _
    refine ⟨w',f',?_,?_,?_⟩
    · intro a ha
      by_cases har : a ≤ r
      · exact (prefixSpan_update_old f r hrN v a har).trans (hsp a har)
      · have he : a = r+1 := by omega
        subst a
        change prefixSpan (Function.update f ⟨r,hrN⟩ v) (r+1) = P (r+1)
        rw [prefixSpan_update_next,hsp r le_rfl,hs]
    · intro t ht
      by_cases htr : t.val < r
      · obtain ⟨ht1,ht2,ht3⟩ := hcol t htr
        refine ⟨?_,?_,?_⟩
        · simpa only [hf t htr,hw t htr] using ht1
        · intro i hi
          have hir : i.val < r := by change i.val < t.val at hi; omega
          simpa only [hf t htr,hw i hir] using ht2 i hi
        · simpa only [hf t htr,hw t htr] using ht3
      · have he : t = ⟨r,hrN⟩ := by apply Fin.ext; change t.val = r; omega
        subst t
        refine ⟨by simpa only [hfnew,hwnew] using hu,?_,?_⟩
        · intro i hi
          have hir : i.val < r := hi
          simpa only [hfnew,hw i hir] using hz ⟨i,hir⟩
        · simpa only [hfnew,hwnew] using hl
    · intro x hx hx0
      apply SchubertGaussianStep.extend_coordinates_zero e
        (fun i : SchubertPivot.column (n := N) r => w i.val) j (P r) (P (r+1)) v
        hdet hz hu hs x hx
      intro i
      cases i with
      | inl i =>
        have hh := hx0 i.val (by have := i.property; omega)
        rw [hw i.val i.property] at hh
        exact hh
      | inr i =>
        have hh := hx0 ⟨r,hrN⟩ (by simp)
        rw [hwnew] at hh
        exact hh

/-- The matrix of the retained columns in the final pivot order. -/
def columnMatrix (w : Equiv.Perm (Fin N)) (f : Fin N → V) : Matrix (Fin N) (Fin N) k :=
  fun i j => e.repr (f j) (w i)

/-- Every raw tensor column is the same retained Gaussian vector under the tensor unit. -/
theorem frame_single (w : Equiv.Perm (Fin N)) (f : Fin N → V) (a : ℕ)
    (j : SchubertPivot.column (n := N) a) :
    (TensorProduct.lid k V) (SchubertPrefix.frameMap e k w (columnMatrix e w f) a (Pi.single j 1)) =
      f j.val := by
  apply e.repr.injective
  ext i
  rw [SchubertGaussianStep.lid_repr]
  change (e.baseChange k).equivFun
    ((e.baseChange k).equivFun.symm (((columnMatrix e w f).submatrix w.symm Subtype.val).mulVec
      (Pi.single j 1))) i = e.repr (f j.val) i
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  simp [columnMatrix]

/-- The entire raw frame range is the exact span of the retained earlier columns. -/
theorem frame_range (w : Equiv.Perm (Fin N)) (f : Fin N → V) (a : ℕ) :
    LinearMap.range ((TensorProduct.lid k V).toLinearMap.comp
      (SchubertPrefix.frameMap e k w (columnMatrix e w f) a)) = prefixSpan (k := k) f a := by
  let F := (TensorProduct.lid k V).toLinearMap.comp (SchubertPrefix.frameMap e k w (columnMatrix e w f) a)
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    have hz : z = ∑ j, z j • Pi.single j 1 := by ext j; simp [Pi.single_apply]
    change F z ∈ prefixSpan f a
    rw [hz,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    change (TensorProduct.lid k V) (SchubertPrefix.frameMap e k w (columnMatrix e w f) a (Pi.single j 1)) ∈ _
    rw [frame_single]
    exact Submodule.subset_span ⟨j.val,j.property,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    exact ⟨Pi.single ⟨j,hj⟩ 1,frame_single e w f a ⟨j,hj⟩⟩

/-- Normalization identifies every retained prefix with its OLD receiving graph. -/
theorem prefix_graph (w : Equiv.Perm (Fin N)) (f : Fin N → V)
    (hup : ∀ i j, i < j → columnMatrix e w f i j = 0)
    (hd : ∀ i, columnMatrix e w f i i = 1) (a : ℕ) :
    prefixSpan (k := k) f a = SubspaceGraphChart.rationalGraphSubspace
      (SchubertNormalization.pivotBasis e w a) (SchubertNormalization.normalized (columnMatrix e w f) a) := by
  rw [← frame_range e w f a,LinearMap.range_comp,SchubertNormalization.scalar_frame_range e k w _ hup hd a]
  rfl

/-- A complete field flag has ONE compatible permutation, lower matrix and every OLD graph. -/
theorem complete (P : ℕ → Submodule k V) (hmono : Monotone P)
    (hdim : ∀ a, a ≤ N → finrank k (P a) = a) :
    ∃ (w : Equiv.Perm (Fin N)) (f : Fin N → V),
      (∀ a, a ≤ N → prefixSpan (k := k) f a = P a) ∧
      (∀ i j, i < j → columnMatrix e w f i j = 0) ∧
      (∀ i, columnMatrix e w f i i = 1) ∧
      (∀ i j, w j < w i → columnMatrix e w f i j = 0) ∧
      (∀ a, a ≤ N → P a = SubspaceGraphChart.rationalGraphSubspace
        (SchubertNormalization.pivotBasis e w a) (SchubertNormalization.normalized (columnMatrix e w f) a)) := by
  obtain ⟨w,f,hsp,hcol,_⟩ := columns e P hmono hdim N le_rfl
  have hup : ∀ i j, i < j → columnMatrix e w f i j = 0 :=
    fun i j hij => (hcol j j.isLt).2.1 i hij
  have hd : ∀ i, columnMatrix e w f i i = 1 := fun i => (hcol i i.isLt).1
  exact ⟨w,f,hsp,hup,hd,fun i j hij => (hcol j j.isLt).2.2 (w i) hij,
    fun a ha => (hsp a ha).symm.trans (prefix_graph e w f hup hd a)⟩

include e in
/-- Positional whole incidence detects numerical rank order, including equal and repeated ranks. -/
theorem subspace_rank_mono {l : ℕ} (S : Fin l → Submodule k V) (hS : Monotone S)
    (i j : Fin l) (h : finrank k (S i) ≤ finrank k (S j)) : S i ≤ S j := by
  let := Module.Finite.of_basis e
  by_cases hij : i ≤ j
  · exact hS hij
  · have hji := hS (le_of_not_ge hij)
    have he : S j = S i := Submodule.eq_of_le_of_finrank_eq hji
      (le_antisymm (Submodule.finrank_mono hji) h)
    exact le_of_eq he.symm
end LocalDensityMass.SchubertGaussianInduction

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertGaussianInduction SchubertNormalization SubspaceGraphChart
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

/-- The numerical rank stage is an stage; rank zero is zero. -/
def quotientFieldFlagGaussianRankStage
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (a : Fin (N+1)) :
    Submodule K (L.quotientFieldBorelLineIndex D m hm K → K) :=
  if ha : a.val = 0 then ⊥ else P q ((hc ⟨a.val-1,by have := a.isLt; omega⟩).choose)

/-- Completeness and ranks give each numerical stage its exact rank. -/
theorem quotientFieldFlagGaussian_rankStage_finrank
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (a : Fin (N+1)) :
    finrank K (L.quotientFieldFlagGaussianRankStage D m hm K s hc q a) = a.val := by
  by_cases ha : a.val = 0
  · have he : L.quotientFieldFlagGaussianRankStage D m hm K s hc q a = ⊥ := dif_pos ha
    rw [he,finrank_bot]
    exact ha.symm
  · have he : L.quotientFieldFlagGaussianRankStage D m hm K s hc q a =
        P q ((hc ⟨a.val-1,by have := a.isLt; omega⟩).choose) := dif_neg ha
    rw [he,L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q]
    have h := (hc ⟨a.val-1,by have := a.isLt; omega⟩).choose_spec
    dsimp only at h
    omega

include e in
/-- Whole incidence makes the numerical stages increasing, including repeated ranks. -/
theorem quotientFieldFlagGaussian_rankStage_monotone
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Monotone (L.quotientFieldFlagGaussianRankStage D m hm K s hc q) := by
  intro a b hab
  change a.val ≤ b.val at hab
  unfold quotientFieldFlagGaussianRankStage
  split_ifs with ha hb hb
  · exact le_rfl
  · exact bot_le
  · omega
  · apply subspace_rank_mono e (P q)
      (L.quotientFieldFlagRationalSubspace_monotone D m hm K s bs q)
    rw [L.quotientFieldFlagRationalSubspace_finrank,
      L.quotientFieldFlagRationalSubspace_finrank]
    have h1 := (hc ⟨a.val-1,by have := a.isLt; omega⟩).choose_spec
    have h2 := (hc ⟨b.val-1,by have := b.isLt; omega⟩).choose_spec
    dsimp only at h1 h2
    omega

include e in
/-- Every stage equals its numerical stage; repeated ranks keep the same whole subspace. -/
theorem quotientFieldFlagGaussian_rankStage_eq
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) (a : Fin (N+1)) (ha : finrank K (s.get t) = a.val) :
    L.quotientFieldFlagGaussianRankStage D m hm K s hc q a = P q t := by
  let := Module.Finite.of_basis e
  unfold quotientFieldFlagGaussianRankStage
  split_ifs with hz
  · symm
    apply Submodule.finrank_eq_zero.mp
    rw [L.quotientFieldFlagRationalSubspace_finrank,ha,hz]
  · have hsel := (hc ⟨a.val-1,by have := a.isLt; omega⟩).choose_spec
    dsimp only at hsel
    apply le_antisymm
    · apply subspace_rank_mono e (P q)
        (L.quotientFieldFlagRationalSubspace_monotone D m hm K s bs q)
      rw [L.quotientFieldFlagRationalSubspace_finrank,
        L.quotientFieldFlagRationalSubspace_finrank]
      omega
    · apply subspace_rank_mono e (P q)
        (L.quotientFieldFlagRationalSubspace_monotone D m hm K s bs q)
      rw [L.quotientFieldFlagRationalSubspace_finrank,
        L.quotientFieldFlagRationalSubspace_finrank]
      omega

/-- ONE compatible permutation and column matrix bind every own-rank field stage.
No current graph equality, column frame or Gaussian certificate is supplied. -/
theorem quotientFieldFlagGaussian_complete
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ (w : Equiv.Perm (Fin N)) (f : Fin N → (L.quotientFieldBorelLineIndex D m hm K → K)),
      (∀ i j, i < j → columnMatrix e w f i j = 0) ∧
      (∀ i, columnMatrix e w f i i = 1) ∧
      (∀ i j, w j < w i → columnMatrix e w f i j = 0) ∧
      (∀ t : Fin s.length, prefixSpan (k := K) f (finrank K (s.get t)) = P q t ∧
        P q t = rationalGraphSubspace (pivotBasis e w (finrank K (s.get t)))
          (normalized (columnMatrix e w f) (finrank K (s.get t)))) := by
  let num (a : ℕ) := L.quotientFieldFlagGaussianRankStage D m hm K s hc q
    ⟨min a N,by have := min_le_right a N; omega⟩
  have hmnum : Monotone num := by
    intro a b hab
    apply L.quotientFieldFlagGaussian_rankStage_monotone D m hm K e s hc q
    exact min_le_min hab le_rfl
  have hdnum : ∀ a, a ≤ N → finrank K (num a) = a := by
    intro a ha
    rw [quotientFieldFlagGaussian_rankStage_finrank]
    exact min_eq_left ha
  obtain ⟨w,f,hsp,hup,hd,hfor,hg⟩ := complete e num hmnum hdnum
  refine ⟨w,f,hup,hd,hfor,?_⟩
  intro t
  have hb : finrank K (s.get t) ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get t)
  have he : num (finrank K (s.get t)) = P q t :=
    L.quotientFieldFlagGaussian_rankStage_eq D m hm K e s hc q t _ (min_eq_left hb).symm
  exact ⟨(hsp _ hb).trans he,he.symm.trans (hg _ hb)⟩

/-- Same chosen Borel supplies all reference and complete-profile data internally. -/
theorem quotientFieldBorelGaussian_complete :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ q : L.quotientFieldFlagClass D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K)
        (X := SpecPoint),
        ∃ (w : Equiv.Perm (Fin N)) (f : Fin N → (L.quotientFieldBorelLineIndex D m hm K → K)),
          (∀ i j, i < j → columnMatrix e w f i j = 0) ∧
          (∀ i, columnMatrix e w f i i = 1) ∧
          (∀ i j, w j < w i → columnMatrix e w f i j = 0) ∧
          ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
            let Q := L.quotientFieldFlagRationalSubspace D m hm K
              (L.quotientFieldBorelChevalleyFlag D m hm K)
              (fun i => L.quotientFieldSubspaceGraphBasis D m hm K
                ((L.quotientFieldBorelChevalleyFlag D m hm K).get i)) q t
            prefixSpan (k := K) f (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t)) = Q ∧
              Q = rationalGraphSubspace
                (pivotBasis e w (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t)))
                (normalized (columnMatrix e w f) (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) := by
  obtain ⟨N,e,he,_,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,fun q => L.quotientFieldFlagGaussian_complete D m hm K e _ hc q⟩
end LocalDensityMass.BasedLattice
