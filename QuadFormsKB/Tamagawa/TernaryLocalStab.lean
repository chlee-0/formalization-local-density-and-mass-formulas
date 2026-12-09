/-
# The stabilizer of $\mathcal O_v^0$: split and ramified places

**Layer:** as in `TernaryFrame.lean`; $\mathcal O$ a **maximal** order, $v$ a finite place.

**Proves**
* *Split places* ($\varphi : D_v \cong M_2(F_v)$, $\varphi(\mathcal O_v) = M_2(\mathfrak o_v)$): if conjugation by $x$ preserves $\mathcal O_v^0$
  then it preserves $\mathcal O_v$ ($\mathcal O_v^0$ generates $\mathcal O_v$: $e_{11} = e_{12}e_{21}$), and the normalizer of $M_2(\mathfrak o_v)$ in
  $GL_2(F_v)$ is $F_v^\times GL_2(\mathfrak o_v)$ (`exists_scalar_mul_unit_of_conj`); hence
  $SO(\mathfrak o_v^3) = K'_v = c_v(\mathcal O_v^\times)$ (`TZFrame.mem_Kv_of_mem_stdStab_split`).
* *Ramified places* ($D_v$ division, $\mathcal O_v = \{\operatorname{nrd} \in \mathfrak o_v\}$): every $c_v(x)$ stabilizes $\mathfrak o_v^3$
  (`TZFrame.cvv_mem_stdStab_ramified`), and $c_v(x) \in K'_v$ iff $\operatorname{ord}_v\operatorname{nrd}x$ is even
  (`TZFrame.cvv_mem_Kv_iff_even`); an $x$ with $\operatorname{ord}_v\operatorname{nrd}x = 1$ exists.

See Voight 2021, Prop. 13.3.4, (13.3.8), Lemma 23.3.? (normalizers of maximal orders, local) [unverified locator], Exercise 23.?;
Weil 1982, §3.7(a).
-/
import QuadFormsKB.Tamagawa.TernaryFrame
import QuadFormsKB.Tamagawa.MatOrder
import QuadFormsKB.Literature.LocalGlobal.HasseMinkowskiFour
import QuadFormsKB.LocalDensity.DVRGeneral
import QuadFormsKB.Tamagawa.QuatOrderLocal

open NumberField IsDedekindDomain Matrix Quaternion WithZero

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.LocalDensity.NF IsLocalization

/-! ### The normalizer of $M_2(\mathfrak o)$ -/

section Normalizer

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

theorem isInteger_iff_le_one (x : Fv) : IsInteger 𝔬 x ↔ Valued.v x ≤ 1 := isInteger_iff_le_one' v x

/-- **The normalizer of $M_2(\mathfrak o_v)$ is $F_v^\times GL_2(\mathfrak o_v)$:** if $XEX^{-1} \in M_2(\mathfrak o_v)$ for every
$E \in M_2(\mathfrak o_v)$, then $X = rY$ with $Y, Y^{-1} \in M_2(\mathfrak o_v)$.

*Proof.* Scale $X$ by an entry of largest absolute value to get $Y$ with integral entries and one entry $Y_{kl} = 1$.
For $E = e_{l,l'}$ ($l' \ne l$) the $(k,k')$ entry of $YE\operatorname{adj}(Y) = \det(Y)\cdot YEY^{-1}$ is $\pm Y_{kl}^2 = \pm1$, so
$\det Y$ is a unit and $Y^{-1} = \det(Y)^{-1}\operatorname{adj}Y$ is integral. -/
theorem exists_scalar_mul_unit_of_conj (X : GL (Fin 2) Fv)
    (h : ∀ E ∈ matOrder 𝔬 Fv, X.val * E * (X⁻¹).val ∈
      matOrder 𝔬 Fv) :
    ∃ r : Fv, r ≠ 0 ∧ r⁻¹ • X.val ∈ matOrder 𝔬 Fv ∧
      r • (X⁻¹).val ∈ matOrder 𝔬 Fv := by
  set M := X.val
  set Mi := (X⁻¹).val
  have hMMi : M * Mi = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hMiM : Mi * M = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨⟨k, l⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun p => Valued.v (M p.1 p.2)) Finset.univ_nonempty
  set r := M k l
  have hr : r ≠ 0 := by
    intro h0
    have hall : M = 0 := Matrix.ext fun i j => by
      have := hmax (i, j) (Finset.mem_univ _)
      simp only [r, h0, map_zero, le_zero_iff, map_eq_zero] at this
      rw [this]; rfl
    have := congrArg Matrix.det hMMi
    rw [hall, Matrix.zero_mul, det_one] at this
    simp at this
  have hvr : Valued.v r ≠ 0 := (map_ne_zero _).2 hr
  set Y := r⁻¹ • M
  have hYint : ∀ i j, Valued.v (Y i j) ≤ 1 := by
    intro i j
    simp only [Y, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 hvr), mul_one]
    exact hmax (i, j) (Finset.mem_univ _)
  have hYkl : Y k l = 1 := by simp [Y, r, inv_mul_cancel₀ hr]
  have hYmem : Y ∈ matOrder 𝔬 Fv := (mem_matOrder).2 fun i j => (isInteger_iff_le_one v _).2 (hYint i j)
  set Yi := r • Mi
  have hYYi : Y * Yi = 1 := by
    simp only [Y, Yi, smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul, hMMi]
  have hconj : ∀ E, Y * E * Yi = M * E * Mi := by
    intro E
    simp only [Y, Yi, smul_mul_assoc, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  -- Yi = det(Y)⁻¹ • adj Y
  have hdetY : Y.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hYYi
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hYi : Yi = (Y.det)⁻¹ • Y.adjugate := by
    have h1 : Yi = Y⁻¹ := (Matrix.inv_eq_right_inv hYYi).symm
    rw [h1, Matrix.inv_def, Ring.inverse_eq_inv']
  -- the key entry
  set l' : Fin 2 := if l = 0 then 1 else 0
  set k' : Fin 2 := if k = 0 then 1 else 0
  have hE : Matrix.single l l' (1 : Fv) ∈ matOrder 𝔬 Fv := single_mem_matOrder l l'
  have hent := (mem_matOrder).1 (h _ hE) k k'
  rw [← hconj, hYi] at hent
  have hkey : (Y * Matrix.single l l' (1 : Fv) * ((Y.det)⁻¹ • Y.adjugate)) k k' = (Y.det)⁻¹ * (Y k l * Y.adjugate l' k') := by
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    fin_cases l <;> simp [l', Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  have hadj : Y.adjugate l' k' = 1 ∨ Y.adjugate l' k' = -1 := by
    rw [Matrix.adjugate_fin_two]
    fin_cases k <;> fin_cases l <;> simp_all [l', k']
  rw [hkey, hYkl, one_mul] at hent
  rw [isInteger_iff_le_one] at hent
  have hvdet : Valued.v Y.det = 1 := by
    have hle : Valued.v Y.det ≤ 1 := by
      rw [Matrix.det_fin_two]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;>
        rw [map_mul] <;> exact mul_le_one' (hYint _ _) (hYint _ _)
    have hge : 1 ≤ Valued.v Y.det := by
      have hpos : 0 < Valued.v Y.det := zero_lt_iff.2 ((map_ne_zero _).2 hdetY)
      rcases hadj with h1 | h1 <;> rw [h1] at hent <;> simp only [mul_one, mul_neg, Valuation.map_neg,
        map_inv₀] at hent <;> exact (inv_le_one₀ hpos).1 hent
    exact le_antisymm hle hge
  refine ⟨r, hr, hYmem, ?_⟩
  rw [show r • Mi = Yi from rfl, hYi]
  refine (mem_matOrder).2 fun i j => (isInteger_iff_le_one v _).2 ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hvdet, inv_one, one_mul, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hYint]

end Normalizer

/-! ### Split places -/

section Split

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] {a b : 𝓞 F}
  {O : Subalgebra (𝓞 F) (QuatF F a b)} (fr : TZFrame O) (v : HeightOneSpectrum (𝓞 F))
  (φ : QuatV v a b ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
  (hφ : (localOrder (v := v) a b O).map ((φ : QuatV v a b →ₐ[v.adicCompletion F] _).restrictScalars
    (v.adicCompletionIntegers F)) = matOrder (v.adicCompletionIntegers F) (v.adicCompletion F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- $E_{12} = \varphi^{-1}(e_{12})$, $E_{21} = \varphi^{-1}(e_{21})$. -/
def E12 : QuatV v a b := φ.symm (Matrix.single 0 1 1)
def E21 : QuatV v a b := φ.symm (Matrix.single 1 0 1)

theorem conj_smul (x : (QuatV v a b)ˣ) (c : Fv) (z : QuatV v a b) :
    (x : QuatV v a b) * (c • z) * ((x⁻¹ : (QuatV v a b)ˣ) : QuatV v a b) =
      c • ((x : QuatV v a b) * z * ((x⁻¹ : (QuatV v a b)ˣ) : QuatV v a b)) := by
  rw [mul_smul_comm, smul_mul_assoc]

/-- The image of a unit under an algebra isomorphism to $M_2$. -/
def matUnit (x : (QuatV v a b)ˣ) : GL (Fin 2) Fv := Units.map (φ : QuatV v a b →* Matrix (Fin 2) (Fin 2) Fv) x

end Split

/-! ### Ramified places -/

section Ramified

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] {a b : 𝓞 F}
  {O : Subalgebra (𝓞 F) (QuatF F a b)} (fr : TZFrame O) (v : HeightOneSpectrum (𝓞 F))
  (hdiv : ∀ x : QuatV v a b, nrd x = 0 → x = 0)
  (heq : localOrder (v := v) a b O = valOrder (R := v.adicCompletionIntegers F) hdiv)

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

end Ramified

end QuadFormsKB.QuatOrder
