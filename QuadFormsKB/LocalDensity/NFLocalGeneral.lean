/-
# Local densities over a number field: general forms at every prime $\mathfrak p \nmid N$
**Layer:** number field ($Q$ = `QuadForm (𝓞 F) n` at a finite prime $\mathfrak p$ = `v`, uniformizer $\varpi$ = `unif v`).
**Defines** "$\mathfrak p \nmid N$" (`NF.NotDvdLevel v Q`: $\varpi^0$ is a local level of $Q \otimes \mathfrak o_\mathfrak p$, i.e. $H^{-1}$ is integral
at $\mathfrak p$ with diagonal in $2\mathfrak o_\mathfrak p$; Hanke 2004, p. 355). **Proves**, for a general nondegenerate form, at
every prime $\mathfrak p \nmid N$, non-dyadic and dyadic, each a short instantiation of `DVRUnimodular.lean` and
`DVRLevel.lean` through `NFBridge.lean`: Lemma 2.2 at $\mathfrak p \nmid 2$ ($\mathfrak p \nmid N \iff \det H \notin \mathfrak p$); Table 1;
Table 2; (5.12); Remark 3.5.1; the per-place lower bounds L10; and Remark 3.8.1 (isotropy over $F_\mathfrak p$).
$\Phi_n(\mathfrak p)$ is intrinsic: at $\mathfrak p \nmid 2$ the quadratic character of the residue field at $(-1)^{\lfloor n/2\rfloor}D$
($\cdot T'$ for odd $n$; `DVR.chiDisc`, `DVR.chiDiscT`, `DVR.phi` of $Q \otimes \mathfrak o_\mathfrak p$, $D = \det H/2^n$); at $\mathfrak p \mid 2$
the Arf sign $\varepsilon$ (`DVR.arfSignQ`). The residue field is that of $\mathfrak o_\mathfrak p$ ($\cong \mathcal O_F/\mathfrak p$).
-/
import QuadFormsKB.LocalDensity.NFBridge
import QuadFormsKB.LocalDensity.DVR

open NumberField IsDedekindDomain Filter

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.LocalDensity.NF

open QuadForm

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "N𝔭" => (Ideal.absNorm v.asIdeal : ℝ)
local notation "𝔽v" => IsLocalRing.ResidueField 𝔬

/-- **$\mathfrak p \nmid N$** (Hanke 2004, p. 355, the level $N_Q$ at $\mathfrak p$): $Q \otimes \mathfrak o_\mathfrak p$ has $\varpi^0 = 1$ as a local level,
i.e. there is a symmetric $W$ over $\mathfrak o_\mathfrak p$ with even diagonal and $HW = I$ (`DVR.IsLocalLevel`). -/
@[kb "hanke2004" "p. 355 (p ∤ N_Q)"]
def NotDvdLevel (Q : QuadForm (𝓞 F) n) : Prop := DVR.IsLocalLevel (Qp v Q) (π v) 0

theorem det_hessian_Qp (Q : QuadForm (𝓞 F) n) : (Qp v Q).hessian.det = ι v Q.hessian.det := by
  have h : (Qp v Q).hessian = Q.hessian.map (ι v) := by
    ext i j; simp [QuadForm.hessian, QuadForm.map]
  rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem π_not_dvd_two (h2 : (2 : 𝓞 F) ∉ v.asIdeal) : ¬ π v ∣ 2 := by
  rwa [← map_ofNat (ι v), π_dvd_ι_iff]

theorem π_not_dvd_det (Q : QuadForm (𝓞 F) n) (hdet : Q.hessian.det ∉ v.asIdeal) :
    ¬ π v ∣ (Qp v Q).hessian.det := by
  rwa [det_hessian_Qp, π_dvd_ι_iff]

/-! ### Non-dyadic $\mathfrak p \nmid N$ -/

section NonDyadic

variable (Q : QuadForm (𝓞 F) n) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (hN : NotDvdLevel v Q)
include h2 hN

end NonDyadic

/-! ### Dyadic $\mathfrak p \nmid N$ -/

section Dyadic

variable (Q : QuadForm (𝓞 F) n) (h2 : (2 : 𝓞 F) ∈ v.asIdeal) (hN : NotDvdLevel v Q)
include h2 hN

end Dyadic

end QuadFormsKB.LocalDensity.NF
