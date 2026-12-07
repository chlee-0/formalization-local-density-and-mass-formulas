/-
Copyright 2026 Jonathan Hanke. Licensed under the Apache License, Version 2.0.
Adapted from Jonathan Hanke’s `QuadFormsKB.LocalDensity.DVR`,
`QuadFormsKB.LocalDensity.Hensel`, and `QuadFormsKB.LocalDensity.DVRGeneral`.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace LocalDensityMass.Hanke.DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **$q$, the size of the residue field** $R/\pi$ (finite in all cases of interest). -/
noncomputable def q (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] : ℕ :=
  Nat.card (IsLocalRing.ResidueField R)

/-- **$\#(R/\pi^j) = q^j$** for a uniformizer $\pi$ and finite residue field. *Proof:* the filtration
$R \supset \pi R \supset \dots \supset \pi^j R$ has successive quotients $\cong R/\pi$ (multiplication by $\pi^i$). -/
theorem card_quot_pow [Finite (IsLocalRing.ResidueField R)] (π : R) (hπ : Irreducible π) (j : ℕ) :
    Nat.card (R ⧸ Ideal.span {π ^ j}) = q R ^ j := by
  have hspan : Ideal.span {π ^ j} = (IsLocalRing.maximalIdeal R) ^ j := by
    rw [← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]
  rw [hspan, ← Submodule.cardQuot_apply,
    _root_.cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field R),
    Submodule.cardQuot_apply]
  rfl

/-- With a finite residue field, every $R/\pi^k$ is finite. -/
theorem finite_quot_pow [Finite (IsLocalRing.ResidueField R)] (π : R) (hπ : Irreducible π) (k : ℕ) :
    Finite (R ⧸ Ideal.span {π ^ k}) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quot_pow π hπ]
  exact pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField R)).ne'

end LocalDensityMass.Hanke.DVR
