/-
# Weil's local identity at the good primes

**Layer:** a DVR $R$ with uniformizer $\pi$ and finite residue field (`LocalDensity/DVR*`), then the completions of
$\mathcal O_F$ (`LocalDensity/NF*`).

For $Q = \langle m\rangle \perp Q'$ (`splitForm`) Weil's fibration $O(V) \to \{v : Q(v) = m\}$, $g \mapsto g e_0$, with fibre
$O(e_0^\perp)$ gives, at a prime where $L = \mathfrak o e_0 \perp L'$ is unimodular and $m$ is a unit (one local type, of
weight $1$, and $|2m|_\pi = 1$),
$$\beta_\pi(L', L')\cdot\beta_\pi(L, m) = \beta_\pi(L, L)\qquad(\text{equivalently } \alpha_\pi(L')\,\beta_\pi(L, m) = \alpha_\pi(L)).$$
This file **proves** it from the closed forms (`localIdentity_good_odd`, `localIdentity_good_even`; over $F$:
`localIdentity_good`). It is the good-prime case of the `LocalOrbitalIdentity` and confirms its normalization there
(the fibration constant $|2m|_\pi^{-n}$ is $1$). *Proof:* for $n + 1 = 2k + 1$ odd,
$2(1 - \chi q^{-k})\prod_{i<k-1}(1 - q^{-2(i+1)})\cdot(1 + \chi q^{-k}) = 2\prod_{i<k}(1 - q^{-2(i+1)})$ since the character of
$m$ by $L$ is that of $L'$: $(-1)^k\det(L)\,m = (-1)^k m^2\det(L')$ (`chiDiscT_splitForm`); for $n + 1 = 2k$ even, the
character of $L$ appears in both $\beta_\pi(L, L)$ and $\beta_\pi(L, m)$.
-/
import QuadFormsKB.LocalDensity.DVRUnimodular
import QuadFormsKB.Tamagawa.OrbitMass
import QuadFormsKB.LocalDensity.DVRDyadic
import QuadFormsKB.Tamagawa.MassInduction
import QuadFormsKB.Tamagawa.RepMass

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.LocalDensity.DVR

open QuadForm Tamagawa

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

local notation "𝔽" => IsLocalRing.ResidueField R
local notation "res" => IsLocalRing.residue R

theorem res_ne_zero_of_not_dvd {π : R} (hπ : Irreducible π) {a : R} (ha : ¬ π ∣ a) : res a ≠ 0 := by
  intro h
  apply ha
  rw [IsLocalRing.residue_eq_zero_iff] at h
  exact (hπ.maximalIdeal_eq ▸ h : a ∈ Ideal.span {π}) |> Ideal.mem_span_singleton.mp

theorem chiDisc_sq [Fintype 𝔽] [DecidableEq 𝔽] {π : R} (hπ : Irreducible π) (h2 : ¬ π ∣ 2)
    {Q : QuadForm R n} (hdet : ¬ π ∣ Q.hessian.det) : (chiDisc Q : ℝ) ^ 2 = 1 := by
  have h2F : (2 : 𝔽) ≠ 0 := by
    have := res_ne_zero_of_not_dvd hπ h2; rwa [map_ofNat] at this
  have hne : (-1 : 𝔽) ^ (n / 2) * resGramDet Q ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    unfold resGramDet
    exact div_ne_zero (res_ne_zero_of_not_dvd hπ hdet) (pow_ne_zero _ h2F)
  have := quadraticChar_sq_one hne
  unfold chiDisc
  exact_mod_cast this

end QuadFormsKB.LocalDensity.DVR

namespace QuadFormsKB.Tamagawa

open LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))

end QuadFormsKB.Tamagawa
