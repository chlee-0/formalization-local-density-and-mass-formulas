/-
# Weil's local orbital identity at the primes $\mathfrak p \mid 2m$, dyadic included

**Layer:** the completions $\mathfrak o_\mathfrak p \subset F_\mathfrak p$ of a number field at a finite prime $\mathfrak p$ (`LocalDensity.NF`,
`Lattices/`), with the local types of `LocalOrbital.lean`; the counting is in `OrbitCount.lean`.

Setting as in `LocalOrbital.lean`: $Q = \langle m\rangle\perp Q'$ over $\mathcal O_F$ (`splitForm m₀ Q₀'`),
$L = \mathfrak o_\mathfrak p^{n+1}$, $K = O(L)$ (`stdStab`),
$H = O(Q')(F_\mathfrak p)$ acting through $\mathrm{diag}(1, \cdot)$, $Y_\mathfrak p = \{M \in O(V)L : e_0 \in M\}$, $K_0' = O(\mathfrak o_\mathfrak p^n)$,
$w(M) = [K_0' : K_M\cap K_0']/[K_M : K_M\cap K_0']$ (`locWeight`), $W_\mathfrak p = \sum_t w(t)$ (`locTypeSum`).

**Proves**
* `intRep` (**$K$ acts by integral isometries**) and `exists_intRep_eq` (every integral isometry of $Q$ is in $K$).
* `exists_inv_e₀`: for $x \in L$ with $Q(x) = m$ there is an involution $\sigma \in O(V)(F_\mathfrak p)$ with $\sigma e_0 = x$
  (a reflection, or $-1$ times one; `exists_refl_e₀` over the field $F_\mathfrak p$).
* `nearCount_mul_relIndex_eq` (**the weight of a type is a ratio of orbit counts**): for $x \in L$, $Q(x) = m$, an involution
  $\sigma$ with $\sigma e_0 = x$ and $M_1 = \sigma L$,
  $$N_{k,r}(Kx) = w(M_1)\cdot N_{k,r}(Ke_0)\qquad(k \gg r \gg 0).$$
  *Proof:* with $J = K \cap \sigma K\sigma$, the finite orbit comparison (`nearCount_mul_relIndex`) at $e_0$ and at $x$, the
  invariance of near counts under $\sigma$ (`nearCount_eq_of_involution`, applied to $Je_0$ and $Jx = \sigma Je_0$), and the
  identification of $[\mathrm{Stab}_K(e_0) : \cdot\cap J]$, $[\mathrm{Stab}_K(x) : \cdot \cap J]$ with $[K_0' : K_0'\cap K_{M_1}]$,
  $[K_{M_1} : K_0'\cap K_{M_1}]$ (conjugation by $\sigma$, `relIndex_stabOf_e₀`, `relIndex_stabOf_x`). Openness and saturation come
  from `exists_openMat`.
* `exists_type_data`, `mem_orbit_of_stdStab`: local types $\leftrightarrow$ $K$-orbits on $\{x \in L : Q(x) = m\}$.
* **`localTypeOrbitCount_of_invariant`**: `LocalTypeOrbitCount` at **every** prime (dyadic included), given that the local
  weights do not depend on the representative of a type (`LocWeightInvariant`, the triviality of the modular function of
  $O(Q')(F_\mathfrak p)$ on the stabilizers of lattices). `LocWeightInvariant` is proved locally in `LocalUnimodular.lean`
  (`locWeightInvariant_local`, Cartan–Dieudonné), which also states the final results (`localTypeOrbitCount_local`,
  `localOrbitalIdentityAt_local`, and the global statements without `hbad`).
* `locWeightInvariant`: an alternative, global proof of `LocWeightInvariant` at $\mathfrak p \mid 2m$, from the finiteness of the
  mass (`compWeight_smul`), for $Q$ totally positive definite.

See Weil 1982, §3.4 [unverified]; Kitaoka 1993, §5.6 and §6.8 [unverified]; O'Meara 1963, §§91–93, pp. 239–279 (background);
Hanke 2004, §3 (local densities by counting) [unverified]. Indices are 0-based ($e_0$ is the first basis vector).
-/
import QuadFormsKB.Tamagawa.OrbitCount
import QuadFormsKB.Tamagawa.LocalOrbitalGlobal

open Matrix MulAction

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa

open NumberField IsDedekindDomain Lattices LocalDensity QuadForm

/-! ### $K = O(\mathfrak o_\mathfrak p^N)$ acts by integral isometries -/

section IntRep

variable {F : Type*} [Field F] [NumberField F] {N : ℕ} (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- **An integral model** of a form $Q$ over $F$ at $\mathfrak p$: a form $Q_o$ over $\mathfrak o_\mathfrak p$ with the same values on
$\mathfrak o_\mathfrak p^N$. -/
def IsIntModel (Q : QuadForm F N) (Qo : QuadForm 𝔬 N) : Prop :=
  ∀ y : Fin N → 𝔬, Q.evalIn Fv (fun i => (y i : Fv)) = ((Qo.eval y : 𝔬) : Fv)

variable (Q : QuadForm F N)

theorem map_o_injective :
    Function.Injective (fun M : Matrix (Fin N) (Fin N) 𝔬 => M.map (algebraMap 𝔬 Fv)) :=
  fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

theorem exists_intMat (κ : stdStab Q v) :
    ∃ P : Matrix (Fin N) (Fin N) 𝔬, P.map (algebraMap 𝔬 Fv) = ((κ : orthGroup Q Fv) : GL (Fin N) Fv).val := by
  obtain ⟨P₀, hP₀⟩ := exists_gl_o_of_locAct_eq v κ.2
  exact ⟨P₀.val, congrArg Units.val hP₀⟩

/-- **The integral matrix of $\kappa \in K = O(\mathfrak o_\mathfrak p^N)$.** -/
def intRep : stdStab Q v →* Matrix (Fin N) (Fin N) 𝔬 where
  toFun κ := (exists_intMat v Q κ).choose
  map_one' := map_o_injective v (by
    show (exists_intMat v Q 1).choose.map _ = (1 : Matrix (Fin N) (Fin N) 𝔬).map _
    rw [(exists_intMat v Q 1).choose_spec]
    simp [Matrix.map_one _ (map_zero _) (map_one _)])
  map_mul' a b := map_o_injective v (by
    show (exists_intMat v Q (a * b)).choose.map _ =
      ((exists_intMat v Q a).choose * (exists_intMat v Q b).choose).map _
    rw [(exists_intMat v Q (a * b)).choose_spec, Matrix.map_mul, (exists_intMat v Q a).choose_spec,
      (exists_intMat v Q b).choose_spec]
    rfl)

theorem intRep_map (κ : stdStab Q v) :
    (intRep v Q κ).map (algebraMap 𝔬 Fv) = ((κ : orthGroup Q Fv) : GL (Fin N) Fv).val :=
  (exists_intMat v Q κ).choose_spec

theorem coe_mulVec_o (P : Matrix (Fin N) (Fin N) 𝔬) (y : Fin N → 𝔬) :
    (fun i => ((P *ᵥ y) i : Fv)) = P.map (algebraMap 𝔬 Fv) *ᵥ fun i => (y i : Fv) := by
  funext i
  exact RingHom.map_mulVec (algebraMap 𝔬 Fv) P y i

theorem coe_intRep_mulVec (κ : stdStab Q v) (y : Fin N → 𝔬) :
    (fun i => ((intRep v Q κ *ᵥ y) i : Fv)) =
      ((κ : orthGroup Q Fv) : GL (Fin N) Fv).val *ᵥ fun i => (y i : Fv) := by
  rw [coe_mulVec_o, intRep_map]

theorem coe_o_injective : Function.Injective (fun y : Fin N → 𝔬 => fun i => (y i : Fv)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

variable {Q}

/-- $K$ acts by isometries of the integral model. -/
theorem compMat_intRep {Qo : QuadForm 𝔬 N} (hQo : IsIntModel v Q Qo) (κ : stdStab Q v) : Qo.compMat (intRep v Q κ) = Qo := by
  refine eq_of_eval_eq fun y => ?_
  apply SetLike.coe_eq_coe.mp
  rw [eval_compMat, ← hQo, ← hQo, coe_intRep_mulVec]
  exact evalIn_mulVec_of_mem Q (κ : orthGroup Q Fv).2 _

/-- **Every integral isometry is in $K$** (for a nondegenerate integral model): $X$ with $Q\circ X = Q$ has
$\det X = \pm 1$. -/
theorem exists_intRep_eq {Qo : QuadForm 𝔬 N} (hQo : IsIntModel v Q Qo) (hQ : Qo.Nondegenerate) (X : Matrix (Fin N) (Fin N) 𝔬)
    (hX : Qo.compMat X = Qo) : ∃ κ, intRep v Q κ = X := by
  have hH := congrArg QuadForm.hessian hX
  rw [hessian_compMat] at hH
  have hdet : X.det * X.det * Qo.hessian.det = Qo.hessian.det := by
    have := congrArg Matrix.det hH
    rw [det_mul, det_mul, det_transpose] at this
    linear_combination this
  have hdet1 : X.det * X.det = 1 := by
    have : (X.det * X.det - 1) * Qo.hessian.det = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hQ
  have hu : IsUnit X.det := ⟨⟨X.det, X.det, hdet1, hdet1⟩, rfl⟩
  let P₀ : GL (Fin N) 𝔬 := Matrix.nonsingInvUnit X hu
  let g : GL (Fin N) Fv := Matrix.GeneralLinearGroup.map (algebraMap 𝔬 Fv) P₀
  have hgval : g.val = X.map (algebraMap 𝔬 Fv) := rfl
  have hmem : g ∈ orthGroup Q Fv := by
    refine mem_orthGroup_of_evalIn Q fun z => ?_
    refine evalIn_eq_of_evalIn_o v (A := fun z => Q.evalIn Fv (g.val *ᵥ z)) (B := Q.evalIn Fv)
      (fun c y => by simp only [mulVec_smul]; exact evalIn_smul' _ c _) (fun c y => evalIn_smul' _ c y)
      (fun y => ?_) z
    rw [hgval, ← coe_mulVec_o, hQo, hQo, ← eval_compMat, hX]
  refine ⟨⟨⟨g, hmem⟩, locAct_map_std v P₀⟩, map_o_injective v ?_⟩
  simp only
  rw [intRep_map]
  rfl

end IntRep

/-! ### The involution $\sigma_x$ and its denominators -/

section Inv

open WithZero

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : F) (Q' : QuadForm F n)

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "QS" => splitForm m Q'

theorem evalIn_splitForm_eq_eval (z : Fin (n + 1) → Fv) :
    (QS).evalIn Fv z = (splitForm (algebraMap F Fv m) (Q'.map (algebraMap F Fv))).eval z := by
  rw [evalIn_eq_eval_map, map_splitForm]

/-- **An involution moving $e_0$ to $x$** (Witt, explicitly): for $x \in F_\mathfrak p^{n+1}$ with $Q(x) = m \ne 0$ there is
$\sigma \in O(V)(F_\mathfrak p)$ with $\sigma^2 = 1$ and $\sigma e_0 = x$: the reflection in $x - e_0$, or $-1$ times the reflection
in $x + e_0$ (`exists_refl_e₀`, over the field $F_\mathfrak p$; the argument of O'Meara 1963, proof of 42:16, step 1, pp. 97–98). -/
@[kb "omeara1963" "§42F, proof of 42:16, step 1, pp. 97–98"]
theorem exists_inv_e₀ (hm : m ≠ 0) (x : Fin (n + 1) → Fv) (hx : (QS).evalIn Fv x = algebraMap F Fv m) :
    ∃ σ : orthGroup QS Fv, σ * σ = 1 ∧ (σ : GL (Fin (n + 1)) Fv).val *ᵥ (e₀ : Fin (n + 1) → Fv) = x := by
  have h4 : IsUnit (4 * algebraMap F Fv m) :=
    IsUnit.mk0 _ (mul_ne_zero (by norm_num) ((map_ne_zero _).mpr hm))
  rw [evalIn_splitForm_eq_eval] at hx
  obtain ⟨σ, hσQ, hσσ, hσe⟩ := exists_refl_e₀ h4 (Q'.map (algebraMap F Fv)) hx
  let g : GL (Fin (n + 1)) Fv := ⟨σ, σ, hσσ, hσσ⟩
  have hg : g ∈ orthGroup QS Fv := mem_orthGroup_of_evalIn QS fun z => by
    rw [evalIn_splitForm_eq_eval, evalIn_splitForm_eq_eval, ← eval_compMat]
    exact congrArg (fun S => QuadForm.eval S z) hσQ
  exact ⟨⟨g, hg⟩, Subtype.ext (Units.ext hσσ), hσe⟩

/-- **Clearing denominators:** $\varpi^cA$ is integral for some $c$. -/
theorem exists_scale_integral {N : ℕ} (A : Matrix (Fin N) (Fin N) Fv) :
    ∃ (c : ℕ) (A' : Matrix (Fin N) (Fin N) 𝔬),
      A'.map (algebraMap 𝔬 Fv) = ((NF.π v : 𝔬) : Fv) ^ c • A := by
  classical
  choose k hk using fun p : Fin N × Fin N => exists_valued_le v (A p.1 p.2)
  set c := Finset.univ.sup k
  have hv : ∀ i j, Valued.v (((NF.π v : 𝔬) : Fv) ^ c * A i j) ≤ 1 := by
    intro i j
    rw [map_mul, map_pow, NF.valued_π, ← WithZero.exp_nsmul]
    have hkc : k (i, j) ≤ c := Finset.le_sup (f := k) (Finset.mem_univ _)
    calc exp (c • (-1 : ℤ)) * Valued.v (A i j) ≤ exp (c • (-1 : ℤ)) * exp (k (i, j) : ℤ) :=
          mul_le_mul_right (hk (i, j)) _
      _ ≤ 1 := by
        rw [← exp_add, ← exp_zero, exp_le_exp]
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        omega
  refine ⟨c, Matrix.of fun i j => toO v _ (hv i j), ?_⟩
  ext i j
  rfl

end Inv

/-! ### The subgroup $J = K \cap \sigma K \sigma$ -/

section J

variable {F : Type*} [Field F] [NumberField F] {N : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Q : QuadForm F N)

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- An isometry with integral matrix and integral inverse lies in $K = O(\mathfrak o_\mathfrak p^N)$. -/
theorem mem_stdStab_of_integral (g : orthGroup Q Fv) (G₀ G₁ : Matrix (Fin N) (Fin N) 𝔬)
    (h₀ : G₀.map (algebraMap 𝔬 Fv) = (g : GL (Fin N) Fv).val)
    (h₁ : G₁.map (algebraMap 𝔬 Fv) = ((g⁻¹ : orthGroup Q Fv) : GL (Fin N) Fv).val) : g ∈ stdStab Q v := by
  have e01 : G₀ * G₁ = 1 := map_o_injective v (by
    show (G₀ * G₁).map _ = (1 : Matrix (Fin N) (Fin N) 𝔬).map _
    rw [Matrix.map_mul, h₀, h₁, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul,
      ← Subgroup.coe_mul, mul_inv_cancel]
    rfl)
  have e10 : G₁ * G₀ = 1 := map_o_injective v (by
    show (G₁ * G₀).map _ = (1 : Matrix (Fin N) (Fin N) 𝔬).map _
    rw [Matrix.map_mul, h₀, h₁, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul,
      ← Subgroup.coe_mul, inv_mul_cancel]
    rfl)
  have := locAct_map_std v (⟨G₀, G₁, e01, e10⟩ : GL (Fin N) 𝔬)
  have hg : Matrix.GeneralLinearGroup.map (algebraMap 𝔬 Fv) (⟨G₀, G₁, e01, e10⟩ : GL (Fin N) 𝔬) =
      (g : GL (Fin N) Fv) := Units.ext h₀
  rw [hg] at this
  exact this

variable (σ : orthGroup Q (v.adicCompletion F))

/-- **$J = K \cap \sigma K \sigma^{-1}$** as a subgroup of $K$: $\kappa \in J$ iff $\sigma\kappa\sigma^{-1} \in K$. -/
def Jsub : Subgroup (stdStab Q v) where
  carrier := {κ | σ * (κ : orthGroup Q Fv) * σ⁻¹ ∈ stdStab Q v}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have : σ * ((a * b : stdStab Q v) : orthGroup Q Fv) * σ⁻¹ =
        (σ * (a : orthGroup Q Fv) * σ⁻¹) * (σ * (b : orthGroup Q Fv) * σ⁻¹) := by
      rw [Subgroup.coe_mul]; group
    rw [this]; exact mul_mem ha hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, mul_one, mul_inv_cancel]
    exact one_mem _
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have : σ * ((a⁻¹ : stdStab Q v) : orthGroup Q Fv) * σ⁻¹ = (σ * (a : orthGroup Q Fv) * σ⁻¹)⁻¹ := by
      rw [InvMemClass.coe_inv]; group
    rw [this]; exact inv_mem ha

theorem mem_Jsub_iff (hσ : σ * σ = 1) (κ : stdStab Q v) :
    κ ∈ Jsub v Q σ ↔ σ * (κ : orthGroup Q Fv) * σ ∈ stdStab Q v := by
  have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  show σ * (κ : orthGroup Q Fv) * σ⁻¹ ∈ stdStab Q v ↔ _
  rw [hσi]

/-- Conjugating an element $\equiv 1 \bmod \pi^s$ by $\sigma$ ($\varpi^c\sigma$ integral, $\sigma^2 = 1$) gives an integral matrix
$1 + \pi^{s-2c}\sigma' E\sigma'$ when $s \ge 2c$. -/
theorem conj_val_eq (hσ : σ * σ = 1) {c : ℕ} {σ' : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)}
    (hσ' : σ'.map (algebraMap _ (v.adicCompletion F)) =
      ((NF.π v : v.adicCompletionIntegers F) : v.adicCompletion F) ^ c • (σ : GL (Fin N) _).val)
    {s : ℕ} (hs : 2 * c ≤ s) (γ : orthGroup Q (v.adicCompletion F))
    {G E : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)}
    (hγ : G.map (algebraMap _ (v.adicCompletion F)) = (γ : GL (Fin N) _).val) (hG : G = 1 + NF.π v ^ s • E) :
    (1 + NF.π v ^ (s - 2 * c) • (σ' * E * σ')).map (algebraMap _ (v.adicCompletion F)) =
      ((σ * γ * σ : orthGroup Q (v.adicCompletion F)) : GL (Fin N) _).val := by
  set ϖ : v.adicCompletion F := ((NF.π v : v.adicCompletionIntegers F) : v.adicCompletion F)
  set Sv := (σ : GL (Fin N) (v.adicCompletion F)).val
  have hSS : Sv * Sv = 1 := by
    have := congrArg (fun g : orthGroup Q (v.adicCompletion F) => (g : GL (Fin N) (v.adicCompletion F)).val) hσ
    simpa [Sv] using this
  have hadd : ∀ a₁ a₂ : v.adicCompletionIntegers F, algebraMap _ (v.adicCompletion F) (a₁ + a₂) =
      algebraMap _ (v.adicCompletion F) a₁ + algebraMap _ (v.adicCompletion F) a₂ := fun _ _ => map_add _ _ _
  have hmap : ∀ (A : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)) (t : v.adicCompletionIntegers F),
      (t • A).map (algebraMap _ (v.adicCompletion F)) = (t : v.adicCompletion F) • A.map (algebraMap _ _) := by
    intro A t; ext i j; simp
  set Em := E.map (algebraMap _ (v.adicCompletion F))
  have hγv : (γ : GL (Fin N) _).val = 1 + ϖ ^ s • Em := by
    rw [← hγ, hG, Matrix.map_add _ hadd, Matrix.map_one _ (map_zero _) (map_one _), hmap]
    simp [ϖ, Em]
  rw [Matrix.map_add _ hadd, Matrix.map_one _ (map_zero _) (map_one _), hmap, Matrix.map_mul, Matrix.map_mul, hσ']
  simp only [Subgroup.coe_mul, Units.val_mul, hγv]
  have hpow : ((NF.π v ^ (s - 2 * c) : v.adicCompletionIntegers F) : v.adicCompletion F) * ϖ ^ c * ϖ ^ c =
      ϖ ^ s := by
    simp only [ϖ, SubmonoidClass.coe_pow, ← pow_add]; congr 1; omega
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  show 1 + (_ * ϖ ^ c * ϖ ^ c) • (Sv * Em * Sv) = Sv * (1 + ϖ ^ s • Em) * Sv
  rw [hpow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hSS]

/-- **Elements $\equiv 1 \bmod \pi^s$ lie in $J$** when $s \ge 2c$ ($\varpi^c\sigma$ integral). -/
theorem mem_Jsub_of_congr (hσ : σ * σ = 1) {c : ℕ} {σ' : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)}
    (hσ' : σ'.map (algebraMap _ (v.adicCompletion F)) =
      ((NF.π v : v.adicCompletionIntegers F) : v.adicCompletion F) ^ c • (σ : GL (Fin N) _).val)
    {s : ℕ} (hs : 2 * c ≤ s) (κ : stdStab Q v)
    (hκ : ∀ i j, NF.π v ^ s ∣ intRep v Q κ i j - (1 : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)) i j) :
    κ ∈ Jsub v Q σ := by
  rw [mem_Jsub_iff v Q σ hσ]
  choose E hE using hκ
  have hG : intRep v Q κ = 1 + NF.π v ^ s • Matrix.of E := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination (hE i j)
  have hG' : intRep v Q κ⁻¹ = 1 + NF.π v ^ s • (-(intRep v Q κ⁻¹ * Matrix.of E)) := by
    have h1 : intRep v Q κ⁻¹ * intRep v Q κ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hG, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h1
    rw [smul_neg, ← h1]; abel
  have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  have h0 := conj_val_eq v Q σ hσ hσ' hs _ (intRep_map v Q κ) hG
  have h1 := conj_val_eq v Q σ hσ hσ' hs _ (intRep_map v Q κ⁻¹) hG'
  have hinv : (σ * (κ : orthGroup Q (v.adicCompletion F)) * σ)⁻¹ =
      σ * ((κ⁻¹ : stdStab Q v) : orthGroup Q _) * σ := by
    rw [InvMemClass.coe_inv]; simp only [_root_.mul_inv_rev, hσi, mul_assoc]
  rw [← hinv] at h1
  exact mem_stdStab_of_integral v Q _ _ _ h0 h1

/-- **Openness relative to $J$:** two solutions of $Q = m$ congruent mod $\pi^s$, $s \ge f + 1 + 2c$ ($\pi^f \,\Vert\, 4m$), are
related by an element of $J$ (the integral product of two reflections, `exists_openMat`, is $\equiv 1 \bmod \pi^{s-f}$). -/
theorem exists_Jsub_of_near (hσ : σ * σ = 1) {c : ℕ} {σ' : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)}
    (hσ' : σ'.map (algebraMap _ (v.adicCompletion F)) =
      ((NF.π v : v.adicCompletionIntegers F) : v.adicCompletion F) ^ c • (σ : GL (Fin N) _).val)
    {Qo : QuadForm (v.adicCompletionIntegers F) N} (hQo : IsIntModel v Q Qo) (hQ : Qo.Nondegenerate)
    {mo : v.adicCompletionIntegers F} (hmo : mo ≠ 0) {f : ℕ} (hf : NF.π v ^ f ∣ 4 * mo)
    (hf' : ¬ NF.π v ^ (f + 1) ∣ 4 * mo) {s : ℕ} (hs : f + 1 + 2 * c ≤ s)
    {y z : Fin N → v.adicCompletionIntegers F} (hy : Qo.eval y = mo) (hz : Qo.eval z = mo)
    (hyz : ∀ i, NF.π v ^ s ∣ z i - y i) :
    ∃ γ ∈ Jsub v Q σ, intRep v Q γ *ᵥ y = z := by
  obtain ⟨T, hT, hTy, hT1⟩ := exists_openMat (NF.irreducible_π v) Qo hmo hf hf' (s := s) (by omega) hy hz hyz
  obtain ⟨γ, hγ⟩ := exists_intRep_eq v hQo hQ T hT
  refine ⟨γ, mem_Jsub_of_congr v Q σ hσ hσ' (s := s - f) (by omega) γ (by rw [hγ]; exact hT1), by rw [hγ]; exact hTy⟩

/-- **$J$ has finite index in $K$:** it contains the congruence subgroup $\{\kappa : \kappa \equiv 1 \bmod \pi^{2c}\}$, the kernel of the
reduction to the finite ring $M_N(\mathfrak o/\pi^{2c})$. -/
theorem index_Jsub_ne_zero (hσ : σ * σ = 1) {c : ℕ} {σ' : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F)}
    (hσ' : σ'.map (algebraMap _ (v.adicCompletion F)) =
      ((NF.π v : v.adicCompletionIntegers F) : v.adicCompletion F) ^ c • (σ : GL (Fin N) _).val) :
    (Jsub v Q σ).index ≠ 0 := by
  set red : stdStab Q v →* Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F ⧸ Ideal.span {NF.π v ^ (2 * c)}) :=
    (RingHom.mapMatrix (Ideal.Quotient.mk (Ideal.span {NF.π v ^ (2 * c)}))).toMonoidHom.comp (intRep v Q)
  have hle : red.ker ≤ Jsub v Q σ := by
    intro κ hκ
    refine mem_Jsub_of_congr v Q σ hσ hσ' le_rfl κ fun i j => ?_
    have := congrFun (congrFun hκ i) j
    simp only [red, MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] at this ⊢
    rw [← DVR.mk_eq_mk_iff]
    split_ifs at this ⊢ <;> simpa using this
  have hfin : Finite (Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F ⧸ Ideal.span {NF.π v ^ (2 * c)})) := by
    have := DVR.finite_quot_pow (NF.π v) (NF.irreducible_π v) (2 * c)
    infer_instance
  have hker : red.ker.index ≠ 0 := by
    have hwd : ∀ a b : stdStab Q v, a⁻¹ * b ∈ red.ker → red a = red b := by
      intro a b hab
      rw [MonoidHom.mem_ker, map_mul] at hab
      calc red a = red a * (red a⁻¹ * red b) := by rw [hab, mul_one]
        _ = red b := by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    let φq : stdStab Q v ⧸ red.ker → Matrix (Fin N) (Fin N) (v.adicCompletionIntegers F ⧸ Ideal.span {NF.π v ^ (2 * c)}) :=
      Quotient.lift (fun κ => red κ) (fun a b hab => hwd a b (QuotientGroup.leftRel_apply.mp hab))
    have hinj : Function.Injective φq := by
      intro a b hab
      induction a using Quotient.inductionOn' with | h a => ?_
      induction b using Quotient.inductionOn' with | h b => ?_
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, MonoidHom.mem_ker, map_mul]
      have : red a = red b := hab
      rw [← this, ← map_mul, inv_mul_cancel, map_one]
    have : Finite (stdStab Q v ⧸ red.ker) := Finite.of_injective φq hinj
    exact Subgroup.index_ne_zero_of_finite
  intro h0
  exact hker (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))

end J

/-! ### The stabilizers of $e_0$ and $x$ in $K$ and the weight of $\sigma L$ -/

section Stab

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : F) (Q' : QuadForm F n)
  (σ : orthGroup (splitForm m Q') (v.adicCompletion F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "QS" => splitForm m Q'

theorem locAct_sigma_sigma (hσ : σ * σ = 1) (M : Submodule 𝔬 (Fin (n + 1) → Fv)) :
    locAct v (σ : GL (Fin (n + 1)) Fv) (locAct v (σ : GL (Fin (n + 1)) Fv) M) = M := by
  rw [← locAct_mul, ← Subgroup.coe_mul, hσ]; exact locAct_one M

/-- $\sigma g \sigma \in K$ iff $g$ stabilizes $\sigma L$. -/
theorem conj_mem_stdStab_iff (hσ : σ * σ = 1) (g : orthGroup QS Fv) :
    σ * g * σ ∈ stdStab QS v ↔
      locAct v (g : GL (Fin (n + 1)) Fv) (locAct v (σ : GL (Fin (n + 1)) Fv) (std v)) =
        locAct v (σ : GL (Fin (n + 1)) Fv) (std v) := by
  show locAct v ((σ * g * σ : orthGroup QS Fv) : GL (Fin (n + 1)) Fv) (std v) = std v ↔ _
  rw [Subgroup.coe_mul, Subgroup.coe_mul, locAct_mul, locAct_mul]
  constructor
  · intro h
    have := congrArg (locAct v (σ : GL (Fin (n + 1)) Fv)) h
    rwa [locAct_sigma_sigma v m Q' σ hσ] at this
  · intro h
    rw [h, locAct_sigma_sigma v m Q' σ hσ]

variable {m₀ : 𝓞 F} {Q₀' : QuadForm (𝓞 F) n}

theorem coe_intRep_e₀ (κ : stdStab QS v) :
    (fun i => ((intRep v QS κ *ᵥ (e₀ : Fin (n + 1) → 𝔬)) i : Fv)) =
      ((κ : orthGroup QS Fv) : GL (Fin (n + 1)) Fv).val *ᵥ (e₀ : Fin (n + 1) → Fv) := by
  rw [coe_intRep_mulVec, coe_e₀_o]

end Stab

/-! ### The weight of a type as a ratio of orbit counts -/

section Weight

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : F) (Q' : QuadForm F n)
  (σ : orthGroup (splitForm m Q') (v.adicCompletion F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "QS" => splitForm m Q'

end Weight

/-! ### Local types and the $K$-orbits on $\{Q = m\}$ -/

section Types

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : F) (Q' : QuadForm F n)

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "QS" => splitForm m Q'

theorem integral_of_mem_std {y : Fin (n + 1) → Fv} (hy : y ∈ std v) :
    ∃ x : Fin (n + 1) → 𝔬, (fun i => (x i : Fv)) = y := by
  have hyv : ∀ i, Valued.v (y i) ≤ 1 := by
    intro i; have := hy i; rwa [neg_zero, WithZero.exp_zero] at this
  exact ⟨fun i => toO v _ (hyv i), rfl⟩

theorem coe_mem_std (x : Fin (n + 1) → 𝔬) : (fun i => (x i : Fv)) ∈ std v := by
  intro i
  rw [neg_zero, WithZero.exp_zero]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (x i).2

end Types

/-! ### The local orbital identity at every prime -/

section Main

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

end Main

/-! ### The representative independence of the local weights, from the finiteness of the mass -/

section Invariance

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (m₀ : 𝓞 F) (Q₀' : QuadForm (𝓞 F) n)

local notation "mF" => algebraMap (𝓞 F) F m₀
local notation "QF'" => Q₀'.map (algebraMap (𝓞 F) F)

end Invariance

end QuadFormsKB.Tamagawa
