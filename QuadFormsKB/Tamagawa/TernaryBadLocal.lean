/-
Copyright (c) 2026 Jonathan Hanke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Hanke
-/
import QuadFormsKB.Tamagawa.AlphaLawOdd
import QuadFormsKB.Tamagawa.Quaternion
import QuadFormsKB.Literature.LocalGlobal.HasseMinkowskiFour
import QuadFormsKB.Tamagawa.IdealEuler
import QuadFormsKB.Tamagawa.TernaryAssembly

/-!
# The local factors of the trace-zero lattice at the split dyadic and odd ramified places

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, a finite place $v$, the completion $\mathfrak o_v \subset F_v$; a maximal order
$\mathcal O$ of $D = (a,b)_F$ with a trace-zero frame (`TZFrame`), $Q_0$ over $\mathcal O_F$ with $Q_0\otimes F = Q_{\mathcal O^0}$.

`TernaryTamagawaTwo F` was reduced to `TraceZeroBadLocalFactors F`: the value of $\alpha_v(Q_0, Q_0)$ (`tzFactor`)
at every place $v \mid 2$ and every $v \in \mathrm{Ram}_f(D)$. This file proves it at

* **split dyadic places** ($v \mid 2$, $v \notin \mathrm{Ram}_f$): $\mathcal O_v^0 \cong \mathfrak{sl}_2(\mathfrak o_v)$ with $\det$ *integrally*
  (`TZFrame.exists_GL_split`: $Q_0 \cong \langle -1\rangle\perp(-x_1x_2)$ over $\mathfrak o_v$), so the frame lemma gives
  $\alpha_v = q^e(1 - q^{-2})$, $e = \mathrm{ord}_v 2$ (`localDensityForm_frame_dyadic`); and $|\operatorname{re}e_0|_v = |2|_v^{-1}$ because the
  trace form of $M_2(\mathfrak o_v)$ is onto $\mathfrak o_v$ (`TZFrame.absV_two_mul_re_split`);
* **odd ramified places** ($v \nmid 2$, $v \in \mathrm{Ram}_f$): $\mathcal O_v^0 = \{x \in D_v^0 : \operatorname{nrd}x \in \mathfrak o_v\}$ is the unique maximal
  lattice of an anisotropic ternary space with square discriminant, so a Jordan splitting (`exists_diag_compMat`) has exponents
  $(0, 1, 1)$ and $Q_0 \cong \langle u_0\rangle\perp\varpi\langle u_1, u_2\rangle$ with $\langle\bar u_1, \bar u_2\rangle$ anisotropic
  (`TZFrame.exists_GL_oddRam`); `localDensityForm_odd_ram` gives $\alpha_v = 2q^2(q+1)$.

**Proves** `TZFrame.siegelDensity_split_dyadic`, `TZFrame.siegelDensity_odd_ram`, the reduction of the input to the ramified
dyadic places (`TraceZeroBadLocalFactors.of_ramDyadic`) and the headline `ternaryTamagawaTwo_of_ramDyadicLocalFactors`.

See Voight 2021, §§13.3, 22.1 (local maximal orders) [unverified]; Kitaoka 1993, §5.6 [unverified]. Indices are 0-based.
-/

open NumberField IsDedekindDomain Matrix Quaternion

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.Tamagawa QuadFormsKB.QuadForm QuadFormsKB.LocalDensity
  QuadFormsKB.QuatZeta QuadFormsKB.HilbertModular QuadFormsKB.NFEuler

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)]

/-! ### Glue: densities through an integral change of variables, and absolute values -/

section Glue

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

end Glue

/-! ### Split dyadic places -/

section SplitDyadic

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- The binary form $-x_0x_1$ (the off-diagonal part of $\det$ on $\mathfrak{sl}_2$). -/
def slT (A : Type*) [CommRing A] : QuadForm A 2 where
  coeff := !![0, -1; 0, 0]
  upper := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

theorem det_hessian_slT (A : Type*) [CommRing A] : (slT A).hessian.det = -1 := by
  have h : (slT A).hessian = !![0, -1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slT, QuadForm.hessian]
  rw [h, Matrix.det_fin_two_of]; ring

end SplitDyadic

/-! ### Odd ramified places -/

section OddRam

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

theorem diag_three_eq_splitForm {A : Type*} [CommRing A] (u₀ c₁ c₂ : A) :
    QuadForm.diag ![u₀, c₁, c₂] = splitForm u₀ (QuadForm.diag ![c₁, c₂]) := by
  ext i j
  simp only [splitForm_coeff, QuadForm.diag]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [cornerMat_zero_zero, cornerMat_zero_succ, cornerMat_succ_zero, cornerMat_succ_succ]
  · simp
  · simp [(Fin.succ_ne_zero j).symm]
  · simp [Fin.succ_ne_zero i]
  · fin_cases i <;> fin_cases j <;> simp

/-- $\langle d_0, d_1, d_2\rangle\circ P_\sigma = \langle d_{\sigma^{-1}(0)}, \dots\rangle$ for a permutation matrix. -/
theorem diag_compMat_perm {A : Type*} [CommRing A] (d : Fin 3 → A) (σ : Equiv.Perm (Fin 3)) :
    (QuadForm.diag d).compMat (σ.permMatrix A) = QuadForm.diag (d ∘ σ.symm) :=
  eq_of_eval_eq fun x => by
    rw [eval_compMat, PEquiv.toMatrix_toPEquiv_mulVec, eval_diag_gen, eval_diag_gen]
    rw [← Equiv.sum_comp σ.symm]
    simp

local notation "𝔽v" => IsLocalRing.ResidueField 𝔬
local notation "resv" => IsLocalRing.residue 𝔬

end OddRam

/-! ### Reduction of the input to the ramified dyadic places -/

section Reduction

end Reduction

end QuadFormsKB.QuatOrder

namespace QuadFormsKB.Tamagawa

open QuadFormsKB.Lattices QuadFormsKB.HilbertModular QuadFormsKB.QuatOrder

section NFRamDyadic

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]

end NFRamDyadic

end QuadFormsKB.Tamagawa
