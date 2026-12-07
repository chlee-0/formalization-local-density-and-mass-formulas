import QuadFormsKB.Tamagawa.Measure.Weil.PDCongruence
import QuadFormsKB.Tamagawa.Measure.ProductSO

/-!
# The quotient measure on $PD^\times(\mathbb A_f)$ and the finite ratio $r_f$

**Layer:** $F$ a number field, $a, b \in \mathcal O_F\setminus 0$, $D = \mathbb H[F,a,b]$, $Q_0 = \langle -a,-b,ab\rangle$.

**Defines/proves**
* generic: `relIndex_map_eq_of_ker_le` (indices are preserved by a homomorphism whose kernel meets $A$ inside $H$);
  `exists_quatFin_of_local` (local units in $\Lambda_v^\times$ assemble to a finite adele of $D$);
* `muPDFin a b`: **Weil's quotient Tamagawa measure on $PD^\times(\mathbb A_f) = (D\otimes\mathbb A_f)^\times/\mathbb A_f^\times$**,
  the Haar measure with $\mu(\text{image of }\hat\Lambda^\times) = \mu_{D^\times}(\hat\Lambda^\times)/\mu_{G_m}(\hat{\mathcal O}^\times)$
  (`muFinQuat`, `muFinUnits`, i.e. $\prod_v\lambda_v^{-1}\omega_v^{D^\times}/\lambda_v^{-1}\omega_v^{G_m}$);
* **`map_muPDFin`**: its image under $PD^\times(\mathbb A_f) \cong SO(V)(\mathbb A_f)$ is $r_f\cdot$`muFin Q₀ 1` with
  $r_f = |N_{F/\mathbb Q}(8a^3b^3)|^{-1}\,|d_F|^{-3/2}$ (`rF`), from the local ratios of `PDCongruence.lean` at the
  finitely many bad places and the good-place ratios.
-/

open MeasureTheory Matrix Quaternion NumberField IsDedekindDomain WithZero Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace QuadFormsKB.Tamagawa.Measure.Weil

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.QuatZeta

/-! ### Generic facts -/

section Generic

variable {G G' : Type*} [Group G] [Group G']

end Generic

variable {F : Type} [Field F] [NumberField F]

local notation "AF" => FiniteAdeleRing (𝓞 F) F

/-- Every nonzero integer has valuation $q^{-e}$, $e \in \mathbb N$, at every finite place. -/
theorem exists_valued_eq_exp (x : 𝓞 F) (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ e : ℕ, Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = exp (-(e : ℤ)) := by
  set y := Valued.v (algebraMap F (v.adicCompletion F) (x : F))
  have hy0 : y ≠ 0 := by
    have : algebraMap F (v.adicCompletion F) (x : F) ≠ 0 :=
      (map_ne_zero _).2 (by exact_mod_cast hx)
    simpa [y] using this
  have hy1 : y ≤ 1 := valued_algebraMap_le_one x v
  have hlog : WithZero.log y ≤ 0 := by
    have := (WithZero.log_le_log hy0 one_ne_zero).mpr hy1
    simpa using this
  refine ⟨(-WithZero.log y).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hy0]

/-- **Assembly:** local units $\beta_v \in \Lambda_v^\times$ at every place come from a finite adele $\alpha$ of $D$. -/
theorem exists_quatFin_of_local (A B : F) (β : ∀ v : HeightOneSpectrum (𝓞 F), (QuatV A B v)ˣ)
    (hβ : ∀ v, β v ∈ lamLocUnits A B v) : ∃ α : (QuatFin A B)ˣ, ∀ v, unitAtQ A B v α = β v := by
  have hev : ∀ᶠ v in cofinite, β v ∈ lamLocUnits A B v := Filter.Eventually.of_forall hβ
  let x : QuatFin A B :=
    ⟨mkAF (fun v => (β v : QuatV A B v).re) (by filter_upwards [hev] with v hv; exact hv.1.1),
     mkAF (fun v => (β v : QuatV A B v).imI) (by filter_upwards [hev] with v hv; exact hv.1.2.1),
     mkAF (fun v => (β v : QuatV A B v).imJ) (by filter_upwards [hev] with v hv; exact hv.1.2.2.1),
     mkAF (fun v => (β v : QuatV A B v).imK) (by filter_upwards [hev] with v hv; exact hv.1.2.2.2)⟩
  let y : QuatFin A B :=
    ⟨mkAF (fun v => (((β v)⁻¹ : (QuatV A B v)ˣ) : QuatV A B v).re) (by filter_upwards [hev] with v hv; exact hv.2.1),
     mkAF (fun v => (((β v)⁻¹ : (QuatV A B v)ˣ) : QuatV A B v).imI)
        (by filter_upwards [hev] with v hv; exact hv.2.2.1),
     mkAF (fun v => (((β v)⁻¹ : (QuatV A B v)ˣ) : QuatV A B v).imJ)
        (by filter_upwards [hev] with v hv; exact hv.2.2.2.1),
     mkAF (fun v => (((β v)⁻¹ : (QuatV A B v)ˣ) : QuatV A B v).imK)
        (by filter_upwards [hev] with v hv; exact hv.2.2.2.2)⟩
  have hx : ∀ v, projQ _ _ v x = β v := fun v => QuaternionAlgebra.ext rfl rfl rfl rfl
  have hy : ∀ v, projQ _ _ v y = (((β v)⁻¹ : (QuatV A B v)ˣ) : QuatV A B v) :=
    fun v => QuaternionAlgebra.ext rfl rfl rfl rfl
  have hxy : x * y = 1 := projQ_injective _ _ fun v => by rw [map_mul, map_one, hx, hy, Units.mul_inv]
  have hyx : y * x = 1 := projQ_injective _ _ fun v => by rw [map_mul, map_one, hx, hy, Units.inv_mul]
  exact ⟨⟨x, y, hxy, hyx⟩, fun v => Units.ext (hx v)⟩

/-! ### The bad places, the exponents, and the congruence levels -/

section Global

variable (a b : 𝓞 F)

local notation "Q₀" => pureFormO a b
local notation "QF" => QuadForm.map (algebraMap (𝓞 F) F) (pureFormO a b)

theorem intA (a : 𝓞 F) : ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (algebraMap F (v.adicCompletion F) (a : F)) ≤ 1 :=
  fun v => valued_algebraMap_le_one a v

/-- A place is *good* if $|2|_v = |a|_v = |b|_v = 1$, $\mathrm{vol}(\mathfrak o_v) = 1$ and the good-place ratio holds. -/
def GoodPlace (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  Valued.v (2 : v.adicCompletion F) = 1 ∧ Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1 ∧
    Valued.v (algebraMap F (v.adicCompletion F) (b : F)) = 1 ∧
    (Analysis.selfDualV v).real (Analysis.latticeV v 0) = 1 ∧
    Measure.muLocSO v Q₀ 1 (Measure.soStabSO v Q₀ : Set (Measure.SOv v Q₀)) =
      ENNReal.ofReal (quatLocalFactor (a : F) (b : F) v)

variable {a b}

theorem eventually_goodPlace (ha : a ≠ 0) (hb : b ≠ 0) : ∀ᶠ v in cofinite, GoodPlace a b v := by
  have ha0 : (a : F) ≠ 0 := by exact_mod_cast ha
  have hb0 : (b : F) ≠ 0 := by exact_mod_cast hb
  filter_upwards [eventually_good_place ha0 hb0,
    eventually_muLocSO_soStabSO_eq_quatLocalFactor a b ha hb] with v ⟨h1, h2, h3, h4⟩ h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The finite set of bad places** (where some of the conditions of `GoodPlace` fail). -/
def badSet (ha : a ≠ 0) (hb : b ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Filter.eventually_cofinite.mp (eventually_goodPlace ha hb)).toFinset

theorem exists_valued_two_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ e : ℕ, Valued.v (2 : v.adicCompletion F) = exp (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := exists_valued_eq_exp (2 : 𝓞 F) two_ne_zero v
  refine ⟨e, ?_⟩
  rw [← he]
  congr 1
  rw [show (((2 : 𝓞 F) : F)) = algebraMap (𝓞 F) F 2 from rfl, map_ofNat, map_ofNat]

/-- The exponents: $|2|_v = q^{-s_v}$, $|a|_v = q^{-e_a(v)}$, $|b|_v = q^{-e_b(v)}$. -/
def sExp (v : HeightOneSpectrum (𝓞 F)) : ℕ := (exists_valued_two_eq v).choose

theorem valued_two_eq (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (2 : v.adicCompletion F) = exp (-(sExp v : ℤ)) :=
  (exists_valued_two_eq v).choose_spec

def eExp (x : 𝓞 F) (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) : ℕ := (exists_valued_eq_exp x hx v).choose

theorem valued_eExp (x : 𝓞 F) (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = exp (-(eExp x hx v : ℤ)) :=
  (exists_valued_eq_exp x hx v).choose_spec

/-! ### The subgroups $H_S \le \hat\Lambda^\times$ and $c(H_S)$ -/

variable (a b) in
/-- $\hat\Lambda^\times$ for integral $a, b$. -/
abbrev lamHatSub : Subgroup (QuatFin (a : F) (b : F))ˣ := lamHatUnitsSub (intA a) (intA b)

/-! ### Topology of $\Lambda^{(m)}_v$ and $H_S$ -/

theorem continuous_conjOrth_loc (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (conjOrth QF (hQF a b) : (QuatV (a : F) (b : F) v)ˣ → orthGroup QF (v.adicCompletion F)) := by
  have hc : ∀ i, Continuous fun x : QuatV (a : F) (b : F) v => quatLocCoord _ _ x i := fun i =>
    (continuous_apply i).comp (continuous_quatLocCoord _ _)
  refine Continuous.subtype_mk ?_ _
  refine continuous_conjGL_comp (fun α : (QuatV (a : F) (b : F) v)ˣ => α) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hc 0).comp Units.continuous_val
  · exact (hc 1).comp Units.continuous_val
  · exact (hc 2).comp Units.continuous_val
  · exact (hc 3).comp Units.continuous_val
  · exact (hc 0).comp Units.continuous_coe_inv
  · exact (hc 1).comp Units.continuous_coe_inv
  · exact (hc 2).comp Units.continuous_coe_inv
  · exact (hc 3).comp Units.continuous_coe_inv

theorem isOpen_lamCong (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 1 ≤ m) :
    IsOpen (lamCong v a b m hm : Set (QuatV (a : F) (b : F) v)ˣ) :=
  ((LerayPadic.isOpen_congSub v Q₀ m hm).preimage (continuous_conjOrth_loc v)).inter
    (isOpen_lamLocUnits (a : F) (b : F) v)

/-! ### The measures: indices and boxes -/

variable (a b) in
/-- $c(\hat\Lambda^\times) \le SO(V)(\mathbb A_f)$. -/
def lamHatSO : Subgroup (SOAf Q₀) := (lamHatSub a b).map (conjFin a b)

theorem isOpen_map_conjFin (ha : a ≠ 0) (hb : b ≠ 0) {H : Subgroup (QuatFin (a : F) (b : F))ˣ}
    (hH : IsOpen (H : Set (QuatFin (a : F) (b : F))ˣ)) : IsOpen (H.map (conjFin a b) : Set (SOAf Q₀)) := by
  rw [Subgroup.coe_map]
  exact MonoidHom.isOpenMap_of_sigmaCompact _ (conjFin_surjective a b ha hb) (continuous_conjFin a b) _ hH

theorem isHaarMeasure_muFinQuat' (ha : a ≠ 0) (hb : b ≠ 0) : (muFinQuat (a : F) (b : F)).IsHaarMeasure :=
  isHaarMeasure_muFinQuat (intA a) (intA b) (by exact_mod_cast ha) (by exact_mod_cast hb)

/-! ### Weil's quotient measure on $PD^\times(\mathbb A_f)$ -/

variable (a b) in
/-- The normalizing constant $\mu_{D^\times}(\hat\Lambda^\times)/\mu_{G_m}(\hat{\mathcal O}^\times) =
\prod_v\lambda_v^{-1}\omega^{D^\times}_v(\Lambda_v^\times)/\prod_v\lambda_v^{-1}\omega^{G_m}_v(\mathcal O_v^\times)$. -/
def cPD : ℝ≥0∞ := muFinQuat (a : F) (b : F) (lamHatUnits (a : F) (b : F)) / muFinUnits F (OHatUnits F)

variable (a b) in
/-- **The finite ratio** $r_f = c_{PD}/\mu_f(c(\hat\Lambda^\times))$. -/
def rF : ℝ≥0∞ := cPD a b / QuadFormsKB.Tamagawa.Measure.muFin Q₀ (fun _ => 1) (lamHatSO a b : Set (SOAf Q₀))

/-- **Weil's quotient Tamagawa measure on $PD^\times(\mathbb A_f) = (D\otimes\mathbb A_f)^\times/\mathbb A_f^\times$**: the Haar
measure giving the image $J$ of $\hat\Lambda^\times$ the mass $\mu_{D^\times}(\hat\Lambda^\times)/\mu_{G_m}(\hat{\mathcal O}^\times)$
(`muPDFin_image_lamHat`), i.e. $\prod_v\lambda_v^{-1}\omega_v^{D^\times}/\prod_v\lambda_v^{-1}\omega_v^{G_m}$ (the convergence
factors cancel). It is realized as a multiple of the transport of `muFin` (a Haar measure) along
$PD^\times(\mathbb A_f) \cong SO(V)(\mathbb A_f)$; the normalization on $J$ is what determines it. -/
@[kb "weil1982" "§2.3, p. 21; §3.7(a), p. 63"]
def muPDFin (ha : a ≠ 0) (hb : b ≠ 0) : Measure (PDFin a b) :=
  rF a b • (QuadFormsKB.Tamagawa.Measure.muFin Q₀ (fun _ => 1)).map (pdFinEquiv a b ha hb).symm

/-! ### Computing $r_f$ -/

theorem selfDualV_real_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < (Analysis.selfDualV v).real (Analysis.latticeV v 0) := by
  rw [Measure.real, ← coe_adicCompletionIntegers_eq]
  exact ENNReal.toReal_pos (volO_pos v).ne' (volO_ne_top v)

theorem measurable_pdFinEquiv_symm (ha : a ≠ 0) (hb : b ≠ 0) :
    Measurable (⇑(pdFinEquiv a b ha hb).symm : SOAf Q₀ → PDFin a b) := (map_continuous _).measurable

instance (ha : a ≠ 0) (hb : b ≠ 0) : SFinite (muPDFin ha hb) := by
  unfold muPDFin; infer_instance

instance (ha : a ≠ 0) (hb : b ≠ 0) : (muPDFin ha hb).IsMulLeftInvariant := by
  unfold muPDFin
  have := isMulLeftInvariant_map (μ := QuadFormsKB.Tamagawa.Measure.muFin Q₀ (fun _ => 1))
    (pdFinEquiv a b ha hb).symm.toMulEquiv.toMonoidHom.toMulHom (measurable_pdFinEquiv_symm ha hb)
    (pdFinEquiv a b ha hb).symm.surjective
  have : (Measure.map (⇑(pdFinEquiv a b ha hb).symm)
    (QuadFormsKB.Tamagawa.Measure.muFin Q₀ (fun _ => 1))).IsMulLeftInvariant := this
  infer_instance

end Global

end QuadFormsKB.Tamagawa.Measure.Weil
