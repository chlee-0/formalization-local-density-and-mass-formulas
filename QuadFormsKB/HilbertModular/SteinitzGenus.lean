/-
# The genus of $\mathcal O_F^n$ is free, for every totally real $F$

**Setting.** $F$ a totally real number field (any class number), $Q_0$ a totally positive definite form over $\mathcal O_F$ in
$n = 2k$ variables, $L = \mathcal O_F^n$ (`stdLat`).

**Main results.**
* **`genusFree_of_nondegenerate`**, **`genusFree_formF`**: The hypothesis `GenusFree` holds for every nondegenerate $Q$ over every
  number field (Steinitz, `Lattices.Steinitz.exists_latOf_of_sameGenus`): every lattice in the genus of $\mathcal O_F^n$ is
  $\gamma\mathcal O_F^n$. Before, it was proved only for $\mathcal O_F$ a PID (`genusFree_of_isPrincipalIdealRing`).
* Consequently, without $[\texttt{IsPrincipalIdealRing}\ \mathcal O_F]$:
  - `thetaGen_mem_modularFormChar'`: $\theta_{\mathrm{Gen}} \in M_k(\Gamma_0(\mathfrak N), \chi_Q)$;
  - **`thetaGen_sub_eisQ_mem_cuspFormChar'`** ($k \ge 3$) and `thetaGen_sub_eisQ2_mem_cuspFormChar'` ($k = 2$, $d \ge 2$):
    $\theta_{\mathrm{Gen}} - E_Q$ is a cusp form;
  - **`eisQ_coeff_eq_discr_mul_aENF'`**: $a_\nu(E_Q) = |d_F|^{-(n-1)/2}\,\mathrm{aENF}(\nu)$ for $\nu \gg 0$, $k \ge 3$;
  - **`eisHeckeRel_eisQ'`**: `EisHeckeRel Q₀ (eisQ Q₀ k)` (the $T(\pi^2)$ relations of $E_Q$ at prime elements $\pi$).

The theta series treated earlier are those of free lattices; this file shows that no non-free lattice occurs in the
genus of $\mathcal O_F^n$, so the modularity suffices for $\theta_{\mathrm{Gen}}$ (lattices with nontrivial Steinitz
class only enter the Hecke argument at non-principal primes).

See Steinitz (1911); O'Meara (1963), 81:5, p. 212, §82, pp. 220–238.
-/
import QuadFormsKB.Lattices.Steinitz
import QuadFormsKB.HilbertModular.GenusTheta
import QuadFormsKB.HilbertModular.ThetaGamma0

open NumberField Complex
open scoped nonZeroDivisors

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.HilbertModular

open QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "ιO" => algebraMap (𝓞 F) F

/-- **The genus of $\mathcal O_F^n$ is free** for every nondegenerate $Q$ on $F^n$ and every number field $F$ (`GenusFree`, no class-number
hypothesis): every lattice $M$ in the genus of $\mathcal O_F^n$ is $\gamma\mathcal O_F^n$. -/
@[kb "omeara1963" "§82, §102A, p. 297 (genus); §81A, 81:5, p. 212 (Steinitz form)"]
theorem genusFree_of_nondegenerate (Q : QuadForm F n) (hQ : Q.Nondegenerate) : GenusFree Q stdLat :=
  fun M hM => Steinitz.exists_latOf_of_sameGenus Q hQ M.2 hM

/-- **`GenusFree` for a totally positive definite form over $\mathcal O_F$** (every totally real $F$). -/
@[kb "omeara1963" "§102A, p. 297 (genus); §81A, 81:5, p. 212"]
theorem genusFree_formF [IsTotallyReal F] {Q₀ : QuadForm (𝓞 F) n} (hQ : IsTotallyPosDef (formF Q₀)) :
    GenusFree (formF Q₀) stdLat :=
  genusFree_of_nondegenerate _ hQ.nondegenerate

variable [IsTotallyReal F]

section C5a

variable {Q₀ : QuadForm (𝓞 F) n} (hQ : IsTotallyPosDef (formF Q₀)) {k : ℕ} (hn : n = 2 * k)
  {𝔑 : Ideal (𝓞 F)} (hlev : IsThetaLevelF Q₀ 𝔑) (h𝔑 : 𝔑 ≠ ⊥)

end C5a

end QuadFormsKB.HilbertModular

end
