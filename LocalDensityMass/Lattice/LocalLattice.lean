module

public import LocalDensityMass.Foundations.LatticeTheory.Normalization
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Based local lattices over a general dyadic DVR. This formulation does not yet
construct the ring of integers of every finite extension of ℚ₂.
-/

namespace LocalDensityMass

/-- The congruence coefficient ring, rather than a supplied count. -/
abbrev CongruenceRing {A : Type*} [CommRing A] (π : A) (r : ℕ) :=
  A ⧸ Ideal.span {π ^ r}

/-- Finiteness of all principal-power quotients follows from a finite residue
ring. No DVR, ramification bound or supplied quotient count is needed. -/
theorem finite_principal_pow_quotient {A κ : Type*} [CommRing A] [CommRing κ]
    [Finite κ] (π : A) (ρ : A →+* κ) (hρ : Function.Surjective ρ)
    (hker : RingHom.ker ρ = Ideal.span {π}) (r : ℕ) :
    Finite (CongruenceRing π r) := by
  haveI : Finite (A ⧸ RingHom.ker ρ) :=
    Finite.of_injective (ρ.quotientKerEquivOfSurjective hρ) (by exact
      (ρ.quotientKerEquivOfSurjective hρ).injective)
  haveI : Finite (A ⧸ Ideal.span {π}) := by rw [← hker]; infer_instance
  have h := Ideal.finite_quotient_pow (I := Ideal.span {π})
    (Submodule.fg_span_singleton π) r
  simpa only [CongruenceRing, Ideal.span_singleton_pow] using h

/-- Arithmetic data of a dyadic discrete valuation ring. The ramification index e
is positive and arbitrary. The fraction-field structure is given by `IsFractionRing`. -/
structure DyadicBase (A κ : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] where
  uniformizer : A
  uniformizer_irreducible : Irreducible uniformizer
  reduction : A →+* κ
  reduction_surjective : Function.Surjective reduction
  reduction_kernel : RingHom.ker reduction = Ideal.span {uniformizer}
  ramificationIndex : ℕ
  ramification_pos : 0 < ramificationIndex
  twoUnit : Aˣ
  two_eq : (2 : A) = (twoUnit : A) * uniformizer ^ ramificationIndex

namespace DyadicBase
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- This keeps the application API while replacing its former input field by a proof. -/
theorem quotient_finite (r : ℕ) : Finite (CongruenceRing D.uniformizer r) :=
  finite_principal_pow_quotient D.uniformizer D.reduction
    D.reduction_surjective D.reduction_kernel r

end DyadicBase

/-- A basis presentation of a nonzero free integral bilinear lattice.
The determinant condition is on the generic fiber, with no real positivity. -/
structure BasedLattice (A F : Type*) [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] (n : ℕ) where
  rank_pos : 0 < n
  gram : Matrix (Fin n) (Fin n) A
  gram_symmetric : gram.IsSymm
  generic_det_ne_zero : (gram.map (algebraMap A F)).det ≠ 0

namespace BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

noncomputable def h : LinearMap.BilinForm A (Fin n → A) := L.gram.toBilin'
noncomputable def Q : QuadraticForm A (Fin n → A) := L.h.toQuadraticMap

theorem h_symmetric : L.h.IsSymm := matrix_bilin_symmetric _ L.gram_symmetric

theorem Q_polar (x y : Fin n → A) :
    QuadraticMap.polar L.Q x y = 2 * L.h x y := paper_polar _ L.h_symmetric x y

theorem generic_nondegenerate : (L.gram.map (algebraMap A F)).toBilin'.Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero).2 L.generic_det_ne_zero

/-- Source `eq1a`: `h(x,L) ⊆ π^i A`. -/
noncomputable def pairingLattice (π : A) (i : ℕ) : Submodule A (Fin n → A) where
  carrier := {x | ∀ y, π ^ i ∣ L.h x y}
  zero_mem' := by simp [h]
  add_mem' := by
    intro x z hx hz y
    simpa using dvd_add (hx y) (hz y)
  smul_mem' := by
    intro a x hx y
    simpa using dvd_mul_of_dvd_right (hx y) a

/-- Source `eq1a`: `B_i = {x ∈ A_i : Q(x) ∈ 2π^i A}`. -/
noncomputable def normLattice (π : A) (i : ℕ) : Submodule A (Fin n → A) where
  carrier := {x | x ∈ L.pairingLattice π i ∧ (2 * π ^ i) ∣ L.Q x}
  zero_mem' := by simp [pairingLattice, Q, h]
  add_mem' := by
    intro x y hx hy
    refine ⟨(L.pairingLattice π i).add_mem hx.1 hy.1, ?_⟩
    have hp : (2 * π ^ i) ∣ 2 * L.h x y := mul_dvd_mul_left 2 (hx.1 y)
    have hq : L.Q (x + y) = L.Q x + L.Q y + 2 * L.h x y := by
      have := L.Q_polar x y
      dsimp [QuadraticMap.polar] at this
      calc
        L.Q (x + y) = L.Q x + L.Q y + (L.Q (x + y) - L.Q x - L.Q y) := by ring
        _ = L.Q x + L.Q y + 2 * L.h x y := by rw [this]
    rw [hq]
    exact dvd_add (dvd_add hx.2 hy.2) hp
  smul_mem' := by
    intro a x hx
    refine ⟨(L.pairingLattice π i).smul_mem a hx.1, ?_⟩
    simpa [QuadraticMap.map_smul, smul_eq_mul, pow_two] using
      dvd_mul_of_dvd_right hx.2 (a * a)

theorem normLattice_le_pairingLattice (π : A) (i : ℕ) :
    L.normLattice π i ≤ L.pairingLattice π i := fun _ hx => hx.1

/-- The paper’s normalized polynomial evaluated in the fraction field.
Integrality is proved below; canonical residue descent is in `ResidualLattice`. -/
noncomputable def normalizedQ (π : A) (i : ℕ) (x : L.normLattice π i) : F :=
  algebraMap A F (L.Q x) / (2 * algebraMap A F π ^ i)

section Normalized
variable [CharZero F] {π : A} (i : ℕ)

theorem normalizedQ_integral (hπ : π ≠ 0) (x : L.normLattice π i) :
    ∃ a : A, algebraMap A F a = L.normalizedQ π i x := by
  have hp : algebraMap A F π ≠ 0 :=
    fun hz => hπ ((IsFractionRing.injective A F) (by simpa using hz))
  have ht : (2 : F) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨a, ha⟩ := x.property.2
  refine ⟨a, ?_⟩
  simp only [normalizedQ, ha, map_mul, map_pow, map_ofNat]
  field_simp

/-- Source `eq2d` before reduction: the polar of `Q/(2π^i)` is `h/π^i`. -/
theorem normalizedQ_polar (hπ : π ≠ 0) (x y : L.normLattice π i) :
    QuadraticMap.polar (L.normalizedQ π i) x y =
      algebraMap A F (L.h x y) / algebraMap A F π ^ i := by
  have hp : algebraMap A F π ≠ 0 :=
    fun hz => hπ ((IsFractionRing.injective A F) (by simpa using hz))
  have ht : (2 : F) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  have hq : L.Q ((x : Fin n → A) + y) = L.Q x + L.Q y + 2 * L.h x y := by
    have hpolar := L.Q_polar x y
    dsimp [QuadraticMap.polar] at hpolar
    calc
      L.Q ((x : Fin n → A) + y) =
          L.Q x + L.Q y + (L.Q ((x : Fin n → A) + y) - L.Q x - L.Q y) := by ring
      _ = L.Q x + L.Q y + 2 * L.h x y := by rw [hpolar]
  simp only [QuadraticMap.polar, normalizedQ, Submodule.coe_add, hq,
    map_add, map_mul, map_ofNat]
  field_simp
  ring
end Normalized

end BasedLattice
end LocalDensityMass
