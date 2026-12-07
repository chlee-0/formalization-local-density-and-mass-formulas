/-
# The ternary lattice $\mathcal O^0$ of a maximal order: frames, local conjugation maps, local stabilizers

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, $D = (a,b)_F$ ($a, b \in \mathcal O_F\setminus0$), $\mathcal O \subseteq D$ an
$\mathcal O_F$-order, and a **trace-zero frame** of $\mathcal O$: an $\mathcal O_F$-basis $e_0, \dots, e_3$ of $\mathcal O$ with
$\operatorname{re}e_1 = \operatorname{re}e_2 = \operatorname{re}e_3 = 0 \ne \operatorname{re}e_0$ (`TZFrame`). Then $e_1, e_2, e_3$ is an
$\mathcal O_F$-basis of $\mathcal O^0 = \{x \in \mathcal O : \operatorname{trd}x = 0\}$, and in these coordinates the reduced norm on
$\mathcal O^0$ is the ternary form $Q_{\mathcal O^0} = \langle -a,-b,ab\rangle\circ P$ (`TZFrame.QF`), $P$ the matrix of
$i,j,k$-coordinates of $e_1, e_2, e_3$.

**Defines/proves** at each finite place $v$:
* the conjugation maps $c_v : D_v^\times \to SO(Q_{\mathcal O^0})(F_v)$ and $c : D^\times \to SO(Q_{\mathcal O^0})(F)$ (`cvv`, `cv0`), compatible
  with the diagonal embedding (`orthMap_cv0`);
* $\mathcal O_v^0 = \mathfrak o_v$-span of the $e_l$ $= \{z \in \mathcal O_v : \operatorname{re}z = 0\}$ (`mem_Ov0_iff`), the image of
  $\mathfrak o_v^3$ (`psiv_mem_Ov0_iff`);
* $c_v(x) \in O(\mathfrak o_v^3)$ iff conjugation by $x$ preserves $\mathcal O_v^0$ (`cvv_mem_stdStab_iff`);
* $K'_v = c_v(\mathcal O_v^\times)$ (`Kv`), contained in $SO(\mathfrak o_v^3)$ (`Kv_le_stdStab`, `Kv_le_soSub`), and
  $c_v(x) \in K'_v \iff x \in F_v^\times\mathcal O_v^\times$ (`cvv_mem_Kv_iff`).

See Voight 2021, §§10.4, 13.3, 17.7 (normalizers), 22.1 (the ternary lattice $\mathcal O^0$); Weil 1982, §3.7(a).
-/
import QuadFormsKB.Tamagawa.TernaryConj
import QuadFormsKB.Tamagawa.QuatOrderGlobal
import QuadFormsKB.Lattices.Local

open NumberField IsDedekindDomain Matrix Quaternion WithZero

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.LocalDensity.NF IsLocalization

/-- The central unit $r \in K^\times \subseteq ((\alpha,\beta)_K)^\times$. -/
def qScalar {K : Type*} [Field K] {α β : K} (r : K) (hr : r ≠ 0) : (ℍ[K,α,β])ˣ :=
  Units.map (algebraMap K ℍ[K,α,β]).toMonoidHom (Units.mk0 r hr)

@[simp] theorem coe_qScalar {K : Type*} [Field K] {α β : K} (r : K) (hr : r ≠ 0) :
    ((qScalar (α := α) (β := β) r hr : (ℍ[K,α,β])ˣ) : ℍ[K,α,β]) = algebraMap K ℍ[K,α,β] r := rfl

theorem qScalar_inv {K : Type*} [Field K] {α β : K} (r : K) (hr : r ≠ 0) :
    (qScalar (α := α) (β := β) r hr)⁻¹ = qScalar r⁻¹ (inv_ne_zero hr) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, coe_qScalar, coe_qScalar, ← map_mul, mul_inv_cancel₀ hr, map_one, Units.val_one]

/-! ### Trace-zero frames -/

section Frame

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

/-- **A trace-zero frame** of an order $\mathcal O$: an $\mathcal O_F$-basis $e_0, \dots, e_3$ of $\mathcal O$ with $e_1, e_2, e_3$ pure
($\operatorname{re} = 0$, i.e. $\operatorname{trd} = 0$) and $\operatorname{re}e_0 \ne 0$.

Fields:
- `isOrder`: $\mathcal O$ is an $\mathcal O_F$-order of $D$;
- `e`: the basis;
- `re_succ`: $\operatorname{re}e_{l+1} = 0$ for $l = 0, 1, 2$;
- `re_zero`: $\operatorname{re}e_0 \ne 0$. -/
structure TZFrame (O : Subalgebra (𝓞 F) (QuatF F a b)) where
  isOrder : IsOrder (𝓞 F) F O
  e : Module.Basis (Fin 4) (𝓞 F) (Subalgebra.toSubmodule O)
  re_succ : ∀ l : Fin 3, (e l.succ : QuatF F a b).re = 0
  re_zero : (e 0 : QuatF F a b).re ≠ 0

variable (fr : TZFrame O)

/-- The matrix $P$ of $i, j, k$-coordinates of $e_1, e_2, e_3$ (column $l$ = coordinates of $e_{l+1}$). -/
def TZFrame.Pm : Matrix (Fin 3) (Fin 3) F := Matrix.of fun r l => imv (fr.e l.succ : QuatF F a b) r

theorem sum_pure (y : Fin 3 → F) (c : Fin 3 → Fin 3 → F) :
    (Quat.pure (∑ l, y l • c l) : QuatF F a b) = ∑ l, y l • (Quat.pure (c l) : QuatF F a b) := by
  simp only [Fin.sum_univ_three, pure_add, pure_smul]

theorem TZFrame.psiP_eq (y : Fin 3 → F) :
    (psiP fr.Pm y : QuatF F a b) = ∑ l, y l • (fr.e l.succ : QuatF F a b) := by
  have h1 : fr.Pm *ᵥ y = ∑ l, y l • (fun r => fr.Pm r l) := by
    ext r; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [psiP, h1, sum_pure]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (fun r => fr.Pm r l) = imv (fr.e l.succ : QuatF F a b) := rfl
  rw [this, pure_imv (fr.re_succ l)]

theorem TZFrame.det_Pm_ne_zero : fr.Pm.det ≠ 0 := by
  intro h0
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hli : LinearIndependent F fun i => (fr.e i : QuatF F a b) := by
    have : Submodule.IsFullLattice F (Subalgebra.toSubmodule O) :=
      { toIsLattice := Submodule.IsLattice.of_fg F fr.isOrder.fg, span_eq_top := fr.isOrder.span }
    have h : ⇑(fr.e.extendOfIsFullLattice F) = fun i => (fr.e i : QuatF F a b) :=
      funext fun i => Module.Basis.extendOfIsFullLattice_apply F fr.e i
    rw [← h]; exact (fr.e.extendOfIsFullLattice F).linearIndependent
  have hs : ∑ l, y l • (fr.e l.succ : QuatF F a b) = 0 := by
    rw [← fr.psiP_eq, psiP, hy]; ext <;> simp [Quat.pure]
  have hli' := hli.comp Fin.succ (Fin.succ_injective _)
  have := (Fintype.linearIndependent_iff.1 hli') y hs
  exact hy0 (funext this)

/-- $P$ as an element of $GL_3(F)$. -/
def TZFrame.PG : GL (Fin 3) F := ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fr.det_Pm_ne_zero)).unit

@[simp] theorem TZFrame.PG_val : (fr.PG : Matrix (Fin 3) (Fin 3) F) = fr.Pm := rfl

/-- **The ternary form of $\mathcal O^0$** in the coordinates $e_1, e_2, e_3$: $Q_{\mathcal O^0} = \langle -a,-b,ab\rangle\circ P$, so
$Q_{\mathcal O^0}(y) = \operatorname{nrd}(\sum_l y_le_{l+1})$ (`TZFrame.eval_QF`). -/
def TZFrame.QF : QuadForm F 3 := (pureForm (algebraMap (𝓞 F) F a) (algebraMap (𝓞 F) F b)).compMat fr.Pm

end Frame

/-! ### The local conjugation maps -/

section LocalMaps

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)} (fr : TZFrame O)
  (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

theorem isInteger_iff_le_one' (x : Fv) : IsInteger 𝔬 x ↔ Valued.v x ≤ 1 := by
  constructor
  · rintro ⟨c, hc⟩; rw [← hc]; exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 c.2
  · intro h; exact ⟨⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h⟩, rfl⟩

/-- $P$ over $F_v$. -/
def TZFrame.PGv : GL (Fin 3) Fv := Matrix.GeneralLinearGroup.map (algebraMap F Fv) fr.PG

theorem TZFrame.PGv_val : (fr.PGv v : Matrix (Fin 3) (Fin 3) Fv) = fr.Pm.map (algebraMap F Fv) := rfl

theorem pureForm_map (K : Type*) [Field K] [Algebra F K] (a' b' : F) :
    (pureForm a' b').map (algebraMap F K) = pureForm (algebraMap F K a') (algebraMap F K b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pureForm, QuadForm.diag, QuadForm.map]

theorem TZFrame.hessian_QF_map :
    fr.QF.hessian.map (algebraMap F Fv) =
      ((pureForm (algebraMap 𝔬 Fv (ι v a)) (algebraMap 𝔬 Fv (ι v b))).compMat
        (fr.PGv v : Matrix (Fin 3) (Fin 3) Fv)).hessian := by
  rw [← QuadForm.hessian_map, TZFrame.QF, ← QuadForm.map_compMat, pureForm_map, TZFrame.PGv_val]
  rfl

theorem TZFrame.hessian_QF_map_self :
    fr.QF.hessian.map (algebraMap F F) =
      ((pureForm (algebraMap (𝓞 F) F a) (algebraMap (𝓞 F) F b)).compMat (fr.PG : Matrix (Fin 3) (Fin 3) F)).hessian := by
  simp [TZFrame.QF]

theorem two_ne_zero_Fv : (2 : Fv) ≠ 0 := two_ne_zero_of_algebra (F := F) Fv

/-- **The local conjugation map** $c_v : D_v^\times \to O(Q_{\mathcal O^0})(F_v)$, $c_v(x) = P^{-1}\,\mathrm{conj}(x)\,P$. -/
def TZFrame.cvv : (QuatV v a b)ˣ →* orthGroup fr.QF Fv where
  toFun x := ⟨cvHom (fr.PGv v) x, by
    rw [mem_orthGroup, fr.hessian_QF_map v]
    exact cvHom_hessian (two_ne_zero_Fv v) _ x⟩
  map_one' := by ext1; exact map_one _
  map_mul' x y := by ext1; exact map_mul _ _ _

@[simp] theorem TZFrame.cvv_coe (x : (QuatV v a b)ˣ) :
    ((fr.cvv v x : orthGroup fr.QF Fv) : GL (Fin 3) Fv) = cvHom (fr.PGv v) x := rfl

/-- **The global conjugation map** $c : D^\times \to O(Q_{\mathcal O^0})(F)$. -/
def TZFrame.cv0 : (QuatF F a b)ˣ →* orthGroup fr.QF F where
  toFun x := ⟨cvHom fr.PG x, by
    rw [mem_orthGroup, fr.hessian_QF_map_self]
    exact cvHom_hessian two_ne_zero _ x⟩
  map_one' := by ext1; exact map_one _
  map_mul' x y := by ext1; exact map_mul _ _ _

@[simp] theorem TZFrame.cv0_coe (x : (QuatF F a b)ˣ) :
    ((fr.cv0 x : orthGroup fr.QF F) : GL (Fin 3) F) = cvHom fr.PG x := rfl

/-- The completion map on units. -/
def complUnits : (QuatF F a b)ˣ →* (QuatV v a b)ˣ := Units.map (complHom v a b).toMonoidHom

@[simp] theorem coe_complUnits (x : (QuatF F a b)ˣ) :
    ((complUnits v x : (QuatV v a b)ˣ) : QuatV v a b) = complHom v a b (x : QuatF F a b) := rfl

theorem complHom_pure (y : Fin 3 → F) :
    complHom v a b (Quat.pure y : QuatF F a b) = Quat.pure (fun r => algebraMap F Fv (y r)) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · rw [complHom_re]; simp [Quat.pure]
  · rw [complHom_imI]; simp [Quat.pure]
  · rw [complHom_imJ]; simp [Quat.pure]
  · rw [complHom_imK]; simp [Quat.pure]

theorem imv_complHom (z : QuatF F a b) : imv (complHom v a b z) = fun r => algebraMap F Fv (imv z r) := by
  funext r; fin_cases r <;> rfl

theorem toMatrix'_conjLin_complUnits (x : (QuatF F a b)ˣ) :
    LinearMap.toMatrix' (conjLin (complUnits v x)) = (LinearMap.toMatrix' (conjLin x)).map (algebraMap F Fv) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.map_apply, LinearMap.toMatrix'_apply, conjLin_apply, conjLin_apply]
  have hs : (Quat.pure (Pi.single j 1) : QuatV v a b) = complHom v a b (Quat.pure (Pi.single j 1)) := by
    rw [complHom_pure]; congr 1; funext r; by_cases h : r = j <;> simp [Pi.single_apply, h]
  rw [hs, coe_complUnits, ← map_inv, coe_complUnits, ← map_mul, ← map_mul, imv_complHom]

end LocalMaps

/-! ### The local lattice $\mathcal O_v^0$ -/

section LocalLattice

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] {a b : 𝓞 F}
  {O : Subalgebra (𝓞 F) (QuatF F a b)} (fr : TZFrame O) (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- Conjugation preserving $\mathcal O_v^0$ (one direction). -/
def ConjPres (S : Submodule 𝔬 (QuatV v a b)) (x : (QuatV v a b)ˣ) : Prop :=
  ∀ z ∈ S, (x : QuatV v a b) * z * ((x⁻¹ : (QuatV v a b)ˣ) : QuatV v a b) ∈ S

/-! ### The subgroup $K'_v = c_v(\mathcal O_v^\times)$ -/

/-- The unit group $\mathcal O_v^\times$ as a subgroup of $D_v^\times$. -/
def unitsOv : Subgroup (QuatV v a b)ˣ where
  carrier := {x | (x : QuatV v a b) ∈ localOrder (v := v) a b O ∧ ((x⁻¹ : (QuatV v a b)ˣ) : QuatV v a b) ∈ localOrder (v := v) a b O}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact Subalgebra.mul_mem _ hx.1 hy.1
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact Subalgebra.mul_mem _ hy.2 hx.2
  one_mem' := ⟨by rw [Units.val_one]; exact Subalgebra.one_mem _, by rw [inv_one, Units.val_one]; exact Subalgebra.one_mem _⟩
  inv_mem' {x} hx := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

end LocalLattice

end QuadFormsKB.QuatOrder
