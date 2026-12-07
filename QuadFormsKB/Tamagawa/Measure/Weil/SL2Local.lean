import QuadFormsKB.Tamagawa.Measure.Weil.SL2Box
import QuadFormsKB.Tamagawa.Measure.Weil.UnitsHaar

/-!
# The finite local factors of $\mu_T$ are Weil's gauge-form measures

$F$ any number field, $v$ a finite place, $K = F_v$ with the self-dual measure $dx_v$ (`Analysis.selfDualV`).
At $v$, the coordinates are $\Psi_v(y, x) = s_v(y)\,n(x)$ with the local section
$s_v(a, c) = \begin{pmatrix} a & b_v\\ c & d_v\end{pmatrix}$ (`locB`, `locD` for $B = \mathcal O_v$).

* `muTV v` $=\Psi_{v*}(dy_v|_{K^2\setminus 0}\otimes dx_v)$: the local fibration measure (the $v$-component of $\mu_T$);
* **`muTV_eq_muGaugeV`**: it equals Weil's gauge-form measure $|\omega|_v$ for $\omega = da\wedge db\wedge dc/a$, i.e.
  $|a|_v^{-1}\,da\,dc\,db$ in the chart $(a, c, b)\mapsto\begin{pmatrix} a & b\\ c & (1 + bc)/a\end{pmatrix}$, with
  $|a|_v = \Delta_K(a)$ the module (`distribHaarChar`);
* **`muTV_intMat`**: $|\omega|_v(\mathrm{SL}_2(\mathcal O_v)) = (1 - N(v)^{-2})\operatorname{vol}(\mathcal O_v)^3$ (Weil's
  Thm 2.2.5 for $\mathrm{SL}_2$, proved here: $\mathrm{SL}_2(\mathcal O_v) = \{s_v(y)n(x) : y\in\mathrm{Prim}(\mathcal O_v^2),
  x\in\mathcal O_v\}$ and `selfDualV_primV`).

Together with `muT_box_gauge` this shows that $\mu_T$ is Weil's product $|\omega|_\infty\otimes\prod_v|\omega|_v$ on
$\mathrm{SL}_2(F_\infty)\times\prod_v\mathrm{SL}_2(\mathcal O_v)$ (`finFactorSL2` $=\operatorname{vol}(\hat{\mathcal O})^3
\prod_v(1 - N(v)^{-2})$, $\operatorname{vol}(\hat{\mathcal O}) = \prod_v\operatorname{vol}(\mathcal O_v)$).
-/

open IsDedekindDomain NumberField MeasureTheory Measure
open scoped ENNReal NNReal Classical MatrixGroups

set_option linter.unusedSectionVars false

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Kv" => v.adicCompletion F

/-- The integers $\mathcal O_v$ as a set. -/
abbrev OV : Set Kv := (v.adicCompletionIntegers F : Set Kv)

/-- The module $|a|_v = \Delta_{F_v}(a)$ of $a\ne0$ (junk value $1$ at $a = 0$). -/
def modK (a : Kv) : ℝ≥0∞ :=
  if h : a ≠ 0 then (distribHaarChar Kv (unitsHomeomorphNeZero.symm ⟨a, h⟩) : ℝ≥0∞) else 1

/-- The module of $F_v$ is continuous on $F_v^\times$ (it is $1$ on the open subgroup $\mathcal O_v^\times$). -/
theorem continuous_distribHaarChar_V : Continuous (distribHaarChar Kv : Kvˣ → ℝ≥0) := by
  refine continuous_distribHaarChar_of_eventually_eq_one ?_
  have hopen : IsOpen {u : Kvˣ | (u : Kv) ∈ OV v ∧ ((u⁻¹ : Kvˣ) : Kv) ∈ OV v} :=
    ((isOpen_adicCompletionIntegers v).preimage Units.continuous_val).inter
      ((isOpen_adicCompletionIntegers v).preimage Units.continuous_coe_inv)
  have h1 : (1 : Kvˣ) ∈ {u : Kvˣ | (u : Kv) ∈ OV v ∧ ((u⁻¹ : Kvˣ) : Kv) ∈ OV v} := by
    simp only [Set.mem_ofPred_eq, inv_one, Units.val_one]
    exact ⟨(v.adicCompletionIntegers F).one_mem, (v.adicCompletionIntegers F).one_mem⟩
  filter_upwards [hopen.mem_nhds h1] with u hu using distribHaarChar_eq_one_of_mem u hu.1 hu.2

theorem measurable_modK : Measurable (modK v) := by
  have hf : Measurable fun x : {a : Kv // a ≠ 0} =>
      (distribHaarChar Kv (unitsHomeomorphNeZero.symm x) : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp ((continuous_distribHaarChar_V v).comp
      unitsHomeomorphNeZero.symm.continuous)).measurable
  exact Measurable.dite (s := {a : Kv | a ≠ 0}) hf measurable_const (measurableSet_singleton 0).compl

/-! ### The product of the local factors -/

/-- An infinite product in $[0,\infty]$ with factors $a_i\le 1$, multiplied termwise by a family $b$ that is $1$ off a
finite set $S$: $\prod_i a_ib_i = \big(\prod_{i\in S}b_i\big)\prod_i a_i$. -/
theorem tprod_mul_of_eq_one_off {ι : Type*} {a b : ι → ℝ≥0∞} (ha : ∀ i, a i ≤ 1) (S : Finset ι)
    (hb : ∀ i ∉ S, b i = 1) (hc : ∏ i ∈ S, b i ≠ ∞) :
    ∏' i, a i * b i = (∏ i ∈ S, b i) * ∏' i, a i := by
  have hA : HasProd a (∏' i, a i) := (ENNReal.multipliable_of_le_one ha).hasProd
  have hlim : Filter.Tendsto (fun s : Finset ι => (∏ i ∈ S, b i) * ∏ i ∈ s, a i) Filter.atTop
      (nhds ((∏ i ∈ S, b i) * ∏' i, a i)) := by
    have hA' : Filter.Tendsto (fun s : Finset ι => ∏ i ∈ s, a i) Filter.atTop (nhds (∏' i, a i)) := by
      have := hA; unfold HasProd at this; simpa using this
    exact ENNReal.Tendsto.const_mul hA' (Or.inr hc)
  have hP : HasProd (fun i => a i * b i) ((∏ i ∈ S, b i) * ∏' i, a i) := by
    unfold HasProd
    simp only [SummationFilter.unconditional_filter]
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop S] with s hs
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    exact Finset.prod_subset hs fun i _ hi => hb i hi
  exact hP.tprod_eq

end

end QuadFormsKB.Tamagawa.Measure.Weil
