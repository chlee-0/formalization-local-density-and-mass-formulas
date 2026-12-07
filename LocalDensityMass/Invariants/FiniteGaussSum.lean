import LocalDensityMass.Lattice.LocalLattice
import LocalDensityMass.Lattice.LatticeIdeals
import LocalDensityMass.Foundations.FlatDescent.ResidueScalars
import LocalDensityMass.Invariants.NormIndexFormula
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic

/-! Finite quadratic sums, with inverse-card averaging and socle primitivity.
No character-normalization change or Gauss-sum admission is used. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "R" m => CongruenceRing π m
local notation:max "mk" m:arg => Ideal.Quotient.mk (Ideal.span {π ^ m})

def levelQuadratic (m : ℕ) : QuadraticForm (R m) (Fin n → R m) :=
  ((L.gram.map (mk m)).toBilin').toQuadraticMap

theorem levelQuadratic_mk (m : ℕ) (x : Fin n → A) :
    L.levelQuadratic D m (fun i => mk m (x i)) = mk m (L.Q x) := by
  simp only [levelQuadratic, Q, h, LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toBilin'_apply, Matrix.map_apply, map_sum, map_mul]

def IsSoclePrimitive (m : ℕ) (χ : AddChar (R m) ℂ) : Prop :=
  ∃ c : A, χ (mk m (π ^ (m - 1) * c)) ≠ 1

def gaussSum (m : ℕ) (χ : AddChar (R m) ℂ) : ℂ := by
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  exact (Nat.card (Fin n → R m) : ℂ)⁻¹ * ∑ x, χ (L.levelQuadratic D m x)

theorem card_levelSpace (m : ℕ) :
    Nat.card (Fin n → R m) = Nat.card κ ^ (n * m) := by
  rw [Nat.card_fun, Nat.card_fin, card_quotient_uniformizer_pow D, ← pow_mul]
  congr 1
  exact Nat.mul_comm m n

theorem gaussSum_eq_one_of_norm_mem (m : ℕ) (χ : AddChar (R m) ℂ)
    (hQ : ∀ x : Fin n → A, L.Q x ∈ Ideal.span {π ^ m}) : L.gaussSum D m χ = 1 := by
  classical
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  have hterm (z : Fin n → R m) : χ (L.levelQuadratic D m z) = 1 := by
    choose x hx using fun i => Ideal.Quotient.mk_surjective (z i)
    have he : z = fun i => mk m (x i) := by ext i; exact (hx i).symm
    rw [he, L.levelQuadratic_mk D m, (Ideal.Quotient.eq_zero_iff_mem).mpr (hQ x)]
    exact χ.map_zero_eq_one
  have hc : (Nat.card (Fin n → R m) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Fin n → R m)).ne'
  change (Nat.card (Fin n → R m) : ℂ)⁻¹ * ∑ z, χ (L.levelQuadratic D m z) = 1
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, inv_mul_cancel₀ hc]

end LocalDensityMass.BasedLattice
namespace LocalDensityMass.DyadicBase
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "R" m => CongruenceRing π m
local notation:max "mk" m:arg => Ideal.Quotient.mk (Ideal.span {π ^ m})

private theorem socle_mk_eq (j : ℕ) {a b : A} (hab : D.reduction a = D.reduction b) :
    mk (e + j + 1) ((2 : A) * π ^ j * a) = mk (e + j + 1) (2 * π ^ j * b) := by
  have hd : a - b ∈ Ideal.span {π} := by
    rw [← D.reduction_kernel, RingHom.mem_ker, map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd
  apply Ideal.Quotient.eq.mpr
  rw [← mul_sub, hc, D.two_eq]
  apply Ideal.mem_span_singleton.mpr
  refine ⟨(D.twoUnit : A) * c, ?_⟩
  rw [pow_succ, pow_add]
  ring

def residueCharacter (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ) : AddChar κ ℂ where
  toFun a := χ (mk (e + j + 1) (2 * π ^ j * (D.reduction_surjective a).choose))
  map_zero_eq_one' := by
    have he : D.reduction (D.reduction_surjective 0).choose = D.reduction 0 := by
      rw [(D.reduction_surjective 0).choose_spec, map_zero]
    rw [D.socle_mk_eq j he]
    simp
  map_add_eq_mul' a b := by
    have he : D.reduction (D.reduction_surjective (a + b)).choose =
        D.reduction ((D.reduction_surjective a).choose + (D.reduction_surjective b).choose) := by
      rw [(D.reduction_surjective (a + b)).choose_spec, map_add,
        (D.reduction_surjective a).choose_spec, (D.reduction_surjective b).choose_spec]
    rw [D.socle_mk_eq j he, mul_add, map_add, χ.map_add_eq_mul]

theorem residueCharacter_apply (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ) (c : A) :
    D.residueCharacter j χ (D.reduction c) = χ (mk (e + j + 1) (2 * π ^ j * c)) := by
  change χ (mk (e + j + 1) (2 * π ^ j * (D.reduction_surjective (D.reduction c)).choose)) = _
  rw [D.socle_mk_eq j (D.reduction_surjective (D.reduction c)).choose_spec]

theorem residueCharacter_ne_one (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ)
    (hχ : BasedLattice.IsSoclePrimitive D (e + j + 1) χ) : D.residueCharacter j χ ≠ 1 := by
  obtain ⟨c, hc⟩ := hχ
  intro he
  let c' : A := (↑(D.twoUnit⁻¹) : A) * c
  have hv := congrArg (fun f : AddChar κ ℂ => f (D.reduction c')) he
  rw [D.residueCharacter_apply] at hv
  have hscale : (2 : A) * π ^ j * c' = π ^ ((e + j + 1) - 1) * c := by
    have hp : e + j + 1 - 1 = e + j := by omega
    rw [hp, D.two_eq, pow_add]
    dsimp [c']
    calc
      _ = ((D.twoUnit : A) * ↑(D.twoUnit⁻¹)) * (π ^ e * π ^ j * c) := by ring
      _ = _ := by rw [D.twoUnit.mul_inv, one_mul]
  rw [hscale] at hv
  exact hc hv

end LocalDensityMass.DyadicBase
namespace LocalDensityMass.BasedLattice
variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
local notation "q" => Nat.card κ

theorem sum_residue_split (lam : AddChar κ ℂ) (h : lam ≠ 1) :
    ∑ a : κ, ∑ b : κ, lam (a * b) = (q : ℂ) := by
  classical
  have hp := AddChar.IsPrimitive.of_ne_one h
  have hi (a : κ) : ∑ b : κ, lam (a * b) = if a = 0 then (q : ℂ) else 0 := by
    by_cases ha : a = 0 <;>
      simpa [ha, mul_comm, Nat.card_eq_fintype_card] using AddChar.sum_mulShift a hp
  simp only [hi]
  simp

private theorem twist_zero (t : κ) (ht : ∀ x : κ, x ^ 2 + x + t ≠ 0) (a b : κ) :
    a * b + t * (a + b) ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  have htwo : (2 : κ) = 0 := CharP.cast_eq_zero κ 2
  constructor
  · intro hz
    by_cases hab : a + b = 0
    · have he : b = a := by linear_combination hab - a * htwo
      have ha : a = 0 := by
        rw [hab, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, he] at hz
        exact mul_self_eq_zero.mp hz
      exact ⟨ha, by simpa [ha] using hab⟩
    · have hr : (a / (a + b)) ^ 2 + a / (a + b) + t = 0 := by
        apply (mul_right_cancel₀ (pow_ne_zero 2 hab))
        field_simp [hab]
        linear_combination hz + a ^ 2 * htwo
      exact False.elim (ht _ hr)
  · rintro ⟨rfl, rfl⟩
    simp

private theorem square_root_nonzero (c : κ) (hc : c ≠ 0) : ∃ s : κ, s ≠ 0 ∧ s ^ 2 = c := by
  have hchar : ringChar κ = 2 := ringChar.eq κ 2
  obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two hchar c
  have he : s ^ 2 = c := by simpa only [pow_two] using hs.symm
  exact ⟨s, fun hz => hc (by simpa [hz] using he.symm), he⟩

theorem sum_residue_twist (lam : AddChar κ ℂ) (h : lam ≠ 1)
    (t : κ) (ht : ∀ x : κ, x ^ 2 + x + t ≠ 0) :
    ∑ a : κ, ∑ b : κ, lam (a * b + t * (a + b) ^ 2) = -(q : ℂ) := by
  classical
  let Q : κ × κ → κ := fun v => v.1 * v.2 + t * (v.1 + v.2) ^ 2
  let S : ℂ := ∑ v : κ × κ, lam (Q v)
  have hscale (c : κ) (hc : c ≠ 0) : ∑ v : κ × κ, lam (c * Q v) = S := by
    obtain ⟨s, hs, hsq⟩ := square_root_nonzero c hc
    let E : (κ × κ) ≃ (κ × κ) :=
      (Equiv.mulLeft₀ s hs).prodCongr (Equiv.mulLeft₀ s hs)
    have he (v : κ × κ) : Q (E v) = c * Q v := by
      change (s * v.1) * (s * v.2) + t * (s * v.1 + s * v.2) ^ 2 =
        c * (v.1 * v.2 + t * (v.1 + v.2) ^ 2)
      rw [← hsq]
      ring
    simpa only [he] using (Fintype.sum_equiv E (fun v => lam (Q (E v)))
      (fun v => lam (Q v)) (fun _ => rfl))
  have hz : ∀ v : κ × κ, Q v = 0 ↔ v = 0 := by
    rintro ⟨a,b⟩
    simpa only [Q, Prod.mk_eq_zero] using twist_zero t ht a b
  have hinner (v : κ × κ) : ∑ c : κ, lam (c * Q v) =
      if v = 0 then (q : ℂ) else 0 := by
    rw [AddChar.sum_mulShift (Q v) (AddChar.IsPrimitive.of_ne_one h), hz]
    by_cases hv : v = 0 <;> simp [hv, Nat.card_eq_fintype_card]
  have hA : (∑ c : κ, ∑ v : κ × κ, lam (c * Q v)) = (q : ℂ) := by
    rw [Finset.sum_comm]
    simp only [hinner]
    simp
  have hB : (∑ c : κ, ∑ v : κ × κ, lam (c * Q v)) =
      (q : ℂ) ^ 2 + ((q : ℂ) - 1) * S := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : κ))]
    simp only [zero_mul, lam.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_prod]
    rw [Finset.sum_congr rfl (fun c hc => hscale c (Finset.ne_of_mem_erase hc))]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : κ)),
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hq : 1 ≤ q := Nat.card_pos (α := κ)
    rw [Nat.cast_sub hq]
    push_cast
    ring
  have hq : (q : ℂ) - 1 ≠ 0 := by
    have hq' : 1 < q := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := κ)
    intro hz
    have he : (q : ℂ) = 1 := sub_eq_zero.mp hz
    have hn : q = 1 := by exact_mod_cast he
    omega
  have hS : S = -(q : ℂ) := by
    apply (mul_left_cancel₀ hq)
    linear_combination hA - hB
  simpa only [S, Q, Fintype.sum_prod_type] using hS

local instance : Algebra (ZMod 2) κ := ZMod.algebra κ 2

theorem no_root_of_trace_one (t : κ) (h : Algebra.trace (ZMod 2) κ t = 1) :
    ∀ x : κ, x ^ 2 + x + t ≠ 0 := by
  have hF (x : κ) : Algebra.trace (ZMod 2) κ (x ^ 2) = Algebra.trace (ZMod 2) κ x := by
    have he := Algebra.trace_eq_of_algEquiv
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) κ) x
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using he
  intro x hx
  have he := congrArg (Algebra.trace (ZMod 2) κ) hx
  rw [map_add, map_add, hF, h, map_zero] at he
  have hz : Algebra.trace (ZMod 2) κ x + Algebra.trace (ZMod 2) κ x = 0 := by
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, htwo, zero_mul]
  rw [hz, zero_add] at he
  exact one_ne_zero he

/-- The twisted residue norm has exactly one zero when its trace parameter is one. -/
theorem card_twistedResidue_zero (t : κ) (ht : Algebra.trace (ZMod 2) κ t = 1) :
    Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 0} = 1 := by
  have hzero (v : {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 0}) :
      v.val = 0 := Prod.mk_eq_zero.mpr
    ((twist_zero t (no_root_of_trace_one t ht) v.val.1 v.val.2).mp v.property)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((hzero x).trans (hzero y).symm)⟩, ⟨⟨0, by simp⟩⟩⟩

end LocalDensityMass.BasedLattice
