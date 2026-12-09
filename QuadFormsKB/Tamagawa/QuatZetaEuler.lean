/-
# The zeta function of a maximal order: Euler product and residue

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, $D = (a,b)_F$ ($ab \ne 0$), $\mathcal O \subset D$ a maximal order.

With $c(\mathfrak n) = \#\{J \subseteq \mathcal O \text{ left ideal} : \operatorname{nrd}(J) = \mathfrak n\}$ (`idealCountO`), the zeta function of $\mathcal O$ in the
reduced-norm normalization is
$$\zeta_{\mathcal O}(s) = \sum_{\mathfrak n}c(\mathfrak n)\,N\mathfrak n^{-s} = \zeta_F(s)\,\zeta_F(s-1)\prod_{\mathfrak p\in\mathrm{Ram}_f(D)}(1 - N\mathfrak p^{1-s})
  \qquad(s > 2)$$
(`hasSum_zetaO`; Voight's $\zeta_{\mathcal O}(s)$ of (26.3.2) is this at $2s$), and
$$\lim_{s\to2^+}(s-2)\,\zeta_{\mathcal O}(s) = \rho_F\,\zeta_F(2)\prod_{\mathfrak p\in\mathrm{Ram}_f(D)}(1 - N\mathfrak p^{-1})\qquad(\texttt{tendsto\_sub\_mul\_zetaO}).$$

*Proof.* `card_ideal_nrd_eq` writes $c((n)) = \prod_{v\mid n}a_v(\operatorname{ord}_vn)$;
the Euler product over exponent vectors
(`hasSum_finsupp_finprod`, `fracIdealEquiv`) with the local factors (`hasSum_localFactor_split/ramified`) and the
Euler product of $\zeta_F$ (`hasProd_dedekindZeta`) give the product; the residue comes from $\zeta_F(1 + t) \sim \rho_F/t$
(`tendsto_mul_dedekindZetaR_one_add`) and the continuity of $\zeta_F$ at $2$.

See Voight, *Quaternion Algebras* (2021), (26.3.2), (26.3.12), Cor. 26.4.7, and 26.5.? (the residue of $\zeta_{\mathcal O}$ in the proof of
Thm. 26.5.4); Weil 1982, §3.1, pp. 36–38 (the multiplicative calculation).
-/
import QuadFormsKB.Tamagawa.GlobalZeta
import QuadFormsKB.Tamagawa.QuatOrderGlobal
import QuadFormsKB.Tamagawa.QuatOrderIdeals
import QuadFormsKB.Tamagawa.IdealEuler
import QuadFormsKB.Tamagawa.LocalRankFive
import QuadFormsKB.Tamagawa.OrbitalEuler
import QuadFormsKB.Tamagawa.QuatIdealLocalGlobal

open NumberField IsDedekindDomain Quaternion Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.LocalDensity.NF QuadFormsKB.Tamagawa QuadFormsKB.NFEuler QuadFormsKB.GlobalZeta

section Count

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)]

end Count

section Zeta

variable {F : Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] {a b : 𝓞 F}
  {O : Subalgebra (𝓞 F) (QuatF F a b)}

/-- **The number of left ideals of $\mathcal O$ with reduced norm $\mathfrak n$** (`Nat.card`; finite for $\mathfrak n \ne 0$). -/
def idealCountO (O : Subalgebra (𝓞 F) (QuatF F a b)) (𝔫 : Ideal (𝓞 F)) : ℕ :=
  Nat.card {J : Ideal O // leftNrdIdeal J = 𝔫}

open Classical in
/-- The local count $a_v(k)$ (`card_localOrder_ideal`): $1$ at ramified $v$, $\sum_{i\le k}N\mathfrak p_v^i$ otherwise. -/
def aLoc (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) : ℕ :=
  if IsRamifiedAt (algebraMap (𝓞 F) F a) (algebraMap (𝓞 F) F b) (NFPlace.finite v) then 1
  else ∑ i ∈ Finset.range (k + 1), Ideal.absNorm v.asIdeal ^ i

open Classical in
/-- The finite set of finite places where $D$ ramifies. -/
def ramFin (ha : a ≠ 0) (hb : b ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  ((ramified_finite_even ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 ha)
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hb)).1.preimage
    (fun v _ w _ h => by injection h : Set.InjOn (fun v : HeightOneSpectrum (𝓞 F) => NFPlace.finite v) _)).toFinset

variable (a b) in
/-- The local summand $f_v(j) = a_v(j)\,N\mathfrak p_v^{-js}$ ($j \ge 0$), $0$ for $j < 0$. -/
def zetaTerm (s : ℝ) (v : HeightOneSpectrum (𝓞 F)) (j : ℤ) : ℝ :=
  if 0 ≤ j then (aLoc a b v j.toNat : ℝ) * ((normP v : ℝ) ^ (-s)) ^ j.toNat else 0

end Zeta

namespace Gen

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}

theorem mem_ramFin (ha : a ≠ 0) (hb : b ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ ramFin ha hb ↔ IsRamifiedAt (algebraMap (𝓞 F) F a) (algebraMap (𝓞 F) F b) (NFPlace.finite v) := by
  simp [ramFin]

end Gen

end QuadFormsKB.QuatOrder
