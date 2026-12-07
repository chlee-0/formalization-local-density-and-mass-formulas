import QuadFormsKB.Tamagawa.Measure.Weil.IdeleMeasures

/-!
# The chart lemma for the Tamagawa measure on $\mathbb A_f^\times$

For a finite set $S$ of finite places and sets $U_v\subseteq F_v^\times$ ($v\in S$), the **box**
$\operatorname{box}(S, U) = \prod_{v\in S}U_v\times\prod_{v\notin S}\mathcal O_v^\times\subseteq\mathbb A_f^\times$ (`ideleBox`).

* **`muFinUnits_ideleBox`**: if each $U_v$ ($v\in S$) is measurable with $\omega_v(U_v) < \infty$, then
  $\mu_f(\operatorname{box}(S,U)) = \mu_f(\hat{\mathcal O}^\times)\cdot\prod_{v\in S}\omega_v(U_v)/\omega_v(\mathcal O_v^\times)$.
* **`muFinUnits_ideleBox_weil`** (Weil's form, AAG §2.3, p. 21): $\mu_f(\operatorname{box}(S,U))\cdot\prod_{v\in S}
  \operatorname{vol}(\mathcal O_v) = |d_F|^{-1/2}\prod_{v\in S}\lambda_v^{-1}\omega_v(U_v)$, i.e.
  $\mu_f = \prod_{v\in S}\lambda_v^{-1}\omega_v\times\prod_{v\notin S}\lambda_v^{-1}\omega_v|_{\mathcal O_v^\times}$ on the chart
  (with $\prod_v\operatorname{vol}(\mathcal O_v) = |d_F|^{-1/2}$ and $\lambda_v^{-1}\omega_v(\mathcal O_v^\times) =
  \operatorname{vol}(\mathcal O_v)$).

Proof: induction on $S$. For $w\notin S$, the image of $\mu_f$ restricted to the other constraints under $g\mapsto g_w$
is invariant under $F_w^\times$ (translation by the single-place idele `mulSingleAt w x`) and finite on compacts
(a compact set is covered by finitely many cosets of the open subgroup $\mathcal O_w^\times$), hence a multiple of
$\omega_w$ (uniqueness of Haar measure); the multiple is read off on $\mathcal O_w^\times$ (as `muFin_boxSO_haar`).
-/

open IsDedekindDomain NumberField MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise Classical

namespace QuadFormsKB.Tamagawa.Measure.Weil

noncomputable section

variable {F : Type} [Field F] [NumberField F]

local notation "AF" => FiniteAdeleRing (𝓞 F) F

local instance (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (v.adicCompletion F)ˣ :=
  (isOpenEmbedding_val_adic v).locallyCompactSpace

instance (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (v.adicCompletion F)ˣ :=
  (isOpenEmbedding_val_adic v).isEmbedding.secondCountableTopology

theorem continuous_unitAt (v : HeightOneSpectrum (𝓞 F)) : Continuous fun g : AFˣ => unitAt g v :=
  Units.continuous_iff.mpr ⟨(RestrictedProduct.continuous_eval v).comp Units.continuous_val,
    (RestrictedProduct.continuous_eval v).comp Units.continuous_coe_inv⟩

theorem measurable_unitAt (v : HeightOneSpectrum (𝓞 F)) : Measurable fun g : AFˣ => unitAt g v :=
  (continuous_unitAt v).measurable

theorem isOpen_unitsVSub (v : HeightOneSpectrum (𝓞 F)) : IsOpen (unitsVSub v) := by
  have h : unitsVSub v = {u : (v.adicCompletion F)ˣ | (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F ∧
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈ v.adicCompletionIntegers F} := by
    ext u
    simp only [unitsVSub, mem_ofPred_eq, HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val,
      map_inv₀]
    constructor
    · intro h; rw [h, inv_one]; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h1, h2⟩
      have h0 : Valued.v (u : v.adicCompletion F) ≠ 0 := by simp
      have := mul_le_mul' (le_refl (Valued.v (u : v.adicCompletion F))) h2
      rw [mul_inv_cancel₀ h0, mul_one] at this
      exact le_antisymm h1 this
  rw [h]
  exact ((isOpen_adicCompletionIntegers v).preimage Units.continuous_val).inter
    ((isOpen_adicCompletionIntegers v).preimage Units.continuous_coe_inv)

theorem one_mem_unitsVSub (v : HeightOneSpectrum (𝓞 F)) : (1 : (v.adicCompletion F)ˣ) ∈ unitsVSub v := by
  simp [unitsVSub]

theorem mul_mem_unitsVSub {v : HeightOneSpectrum (𝓞 F)} {x y : (v.adicCompletion F)ˣ} (hx : x ∈ unitsVSub v)
    (hy : y ∈ unitsVSub v) : x * y ∈ unitsVSub v := by
  simp only [unitsVSub, mem_ofPred_eq, Units.val_mul, map_mul] at hx hy ⊢
  rw [hx, hy, one_mul]

theorem inv_mem_unitsVSub {v : HeightOneSpectrum (𝓞 F)} {x : (v.adicCompletion F)ˣ} (hx : x ∈ unitsVSub v) :
    x⁻¹ ∈ unitsVSub v := by
  simp only [unitsVSub, mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at hx ⊢
  rw [hx, inv_one]

/-- The box $\prod_{v\in S}U_v\times\prod_{v\notin S}\mathcal O_v^\times\subseteq\mathbb A_f^\times$. -/
def ideleBox (S : Finset (HeightOneSpectrum (𝓞 F))) (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)ˣ) :
    Set AFˣ :=
  {g | ∀ v, unitAt g v ∈ (if v ∈ S then U v else unitsVSub v)}

theorem measurableSet_ideleBox (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)ˣ) (hU : ∀ v ∈ S, MeasurableSet (U v)) :
    MeasurableSet (ideleBox S U) := by
  have : ideleBox S U = ⋂ v, (fun g : AFˣ => unitAt g v) ⁻¹' (if v ∈ S then U v else unitsVSub v) := by
    ext g; simp [ideleBox]
  rw [this]
  refine MeasurableSet.iInter fun v => measurable_unitAt v ?_
  split_ifs with h
  · exact hU v h
  · exact measurableSet_unitsVSub v

theorem unitAt_one (v : HeightOneSpectrum (𝓞 F)) : unitAt (1 : AFˣ) v = 1 := Units.ext rfl

theorem unitAt_mulSingleAt (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ) :
    unitAt (mulSingleAt w x) w = x :=
  Units.ext (by change Pi.mulSingle w (x : w.adicCompletion F) w = x; simp)

theorem unitAt_mulSingleAt_of_ne {w v : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (x : (w.adicCompletion F)ˣ) :
    unitAt (mulSingleAt w x) v = 1 :=
  Units.ext (by change Pi.mulSingle w (x : w.adicCompletion F) v = 1; simp [Pi.mulSingle_eq_of_ne h])

theorem ideleBox_empty (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)ˣ) :
    ideleBox ∅ U = (OHatUnits F : Set AFˣ) := by
  ext g
  simp only [ideleBox, Finset.notMem_empty, ite_false, mem_ofPred_eq, SetLike.mem_coe, mem_OHatUnits]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have := h v
      simp only [unitsVSub, mem_ofPred_eq, unitAt_val] at this
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr this.le
    · have := inv_mem_unitsVSub (h v)
      have h' : unitAt g⁻¹ v = (unitAt g v)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← unitAt_mul, inv_mul_cancel, unitAt_one]
      rw [← h'] at this
      simp only [unitsVSub, mem_ofPred_eq, unitAt_val] at this
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr this.le
  · rintro ⟨h1, h2⟩ v
    have := distribHaarChar_eq_one_of_mem (unitAt g v) (h1 v) (h2 v)
    have hv1 : Valued.v ((g : AF) v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (h1 v)
    have hv2 : Valued.v (((g⁻¹ : AFˣ) : AF) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (h2 v)
    have hprod : Valued.v ((g : AF) v) * Valued.v (((g⁻¹ : AFˣ) : AF) v) = 1 := by
      rw [← map_mul]
      have : (g : AF) v * ((g⁻¹ : AFˣ) : AF) v = 1 := congrArg (fun x : AF => x v) g.mul_inv
      rw [this, map_one]
    change Valued.v ((g : AF) v) = 1
    refine le_antisymm hv1 ?_
    by_contra hlt
    push Not at hlt
    have : Valued.v ((g : AF) v) * Valued.v (((g⁻¹ : AFˣ) : AF) v) < 1 :=
      mul_lt_one_of_lt_of_le hlt hv2
    rw [hprod] at this
    exact lt_irrefl _ this

/-! ### The induction step -/

theorem omegaV_unitsVSub_ne_zero (v : HeightOneSpectrum (𝓞 F)) : omegaV v (unitsVSub v) ≠ 0 :=
  (isOpen_unitsVSub v).measure_ne_zero _ ⟨1, one_mem_unitsVSub v⟩

theorem omegaV_unitsVSub_ne_top (v : HeightOneSpectrum (𝓞 F)) : omegaV v (unitsVSub v) ≠ ⊤ := by
  rw [omegaV_unitsVSub]
  exact ne_top_of_le_ne_top (b := Analysis.selfDualV v (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (volO_ne_top v)
    (measure_mono fun x hx => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (le_of_eq hx))

end

end QuadFormsKB.Tamagawa.Measure.Weil
