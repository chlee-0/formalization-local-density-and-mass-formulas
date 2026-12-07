import LocalDensityMass.Invariants.FiniteGaussSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two binary planes and their finite normalized Gauss sums. -/
noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "q" => Nat.card κ
local notation:max "R" m:arg => CongruenceRing π m
local notation:max "mk" m:arg => Ideal.Quotient.mk (Ideal.span {π ^ m})

private theorem map_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A F a ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective A F).ne ha

include D in
private theorem delta_ne_zero (τ : A) : (1 : A) + 4 * τ ≠ 0 := by
  intro hz
  have hρ := congrArg D.reduction hz
  have h2 : (2 : κ) = 0 := CharP.cast_eq_zero κ 2
  have h4 : (4 : κ) = 0 := by linear_combination 2 * h2
  have he : (1 : κ) = 0 := by simpa only [map_add, map_one, map_mul,
    map_ofNat, map_zero, h4, zero_mul, add_zero] using hρ
  exact one_ne_zero he

def hyperbolicPlane (j : ℕ) : BasedLattice A F 2 where
  rank_pos := by decide
  gram := π ^ j • !![0, 1; 1, 0]
  gram_symmetric := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.smul_apply]
  generic_det_ne_zero := by
    have hπF := map_ne_zero (F := F) D.uniformizer_irreducible.ne_zero
    have hd : ((π ^ j • !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) A).map
        (algebraMap A F)).det = -((algebraMap A F π) ^ j) ^ 2 := by
      simp [Matrix.det_fin_two, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
    rw [hd]
    exact neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hπF))

theorem hyperbolicPlane_Q (j : ℕ) (x : Fin 2 → A) :
    (hyperbolicPlane (F := F) D j).Q x = 2 * π ^ j * (x 0 * x 1) := by
  simp [Q, h, hyperbolicPlane, Matrix.toBilin'_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul]
  ring

def twistedPlane (j : ℕ) (τ : A) : BasedLattice A F 2 where
  rank_pos := by decide
  gram := π ^ j • !![2 * τ, 1 + 2 * τ; 1 + 2 * τ, 2 * τ]
  gram_symmetric := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.smul_apply]
  generic_det_ne_zero := by
    have hπF := map_ne_zero (F := F) D.uniformizer_irreducible.ne_zero
    have hΔF := map_ne_zero (F := F) (delta_ne_zero D τ)
    have hd : ((π ^ j • !![2 * τ, 1 + 2 * τ; 1 + 2 * τ, 2 * τ] :
        Matrix (Fin 2) (Fin 2) A).map (algebraMap A F)).det =
        -(algebraMap A F (1 + 4 * τ)) * ((algebraMap A F π) ^ j) ^ 2 := by
      simp [Matrix.det_fin_two, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_ofNat] <;> ring
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr hΔF) (pow_ne_zero _ (pow_ne_zero _ hπF))

theorem twistedPlane_Q (j : ℕ) (τ : A) (x : Fin 2 → A) :
    (twistedPlane (F := F) D j τ).Q x =
      2 * π ^ j * (x 0 * x 1 + τ * (x 0 + x 1) ^ 2) := by
  simp [Q, h, twistedPlane, Matrix.toBilin'_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul]
  ring

private def levelReduction (m : ℕ) (hm : 0 < m) : R m →+* κ :=
  Ideal.Quotient.lift _ D.reduction (by
    intro a ha
    have hπ : D.reduction π = 0 := by
      apply RingHom.mem_ker.mp
      rw [D.reduction_kernel]
      exact Ideal.mem_span_singleton_self π
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_pow, hπ, zero_pow (Nat.ne_of_gt hm), zero_mul])

private theorem levelReduction_mk (m : ℕ) (hm : 0 < m) (a : A) :
    levelReduction D m hm (mk m a) = D.reduction a := rfl

private def residueVector (m : ℕ) (hm : 0 < m) : (Fin 2 → R m) →+ (Fin 2 → κ) where
  toFun x i := levelReduction D m hm (x i)
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ _ _

private theorem residueVector_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (residueVector D m hm) := by
  intro y
  choose a ha using fun i => D.reduction_surjective (y i)
  refine ⟨fun i => mk m (a i), ?_⟩
  ext i
  exact ha i

private theorem average_comp_surjective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (g : H → ℂ) :
    (Nat.card G : ℂ)⁻¹ * ∑ x : G, g (f x) = (Nat.card H : ℂ)⁻¹ * ∑ y : H, g y := by
  classical
  have hshift (y : H) : ∑ x : G, g (f x + y) = ∑ x : G, g (f x) := by
    obtain ⟨a, ha⟩ := hf y
    exact Fintype.sum_bijective (fun x : G => x + a) (AddGroup.addRight_bijective a)
      (fun x => g (f x + y)) (fun x => g (f x)) (fun x => by rw [map_add, ha])
  have hshift' (x : G) : ∑ y : H, g (f x + y) = ∑ y : H, g y :=
    Fintype.sum_bijective (fun y : H => f x + y) (AddGroup.addLeft_bijective (f x))
      _ _ (fun _ => rfl)
  have he : (Nat.card H : ℂ) * (∑ x : G, g (f x)) =
      (Nat.card G : ℂ) * (∑ y : H, g y) := by
    calc
      _ = ∑ y : H, ∑ x : G, g (f x + y) := by
        simp only [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
      _ = ∑ x : G, ∑ y : H, g (f x + y) := Finset.sum_comm
      _ = _ := by simp only [hshift', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  field_simp [hG, hH]
  linear_combination he

private theorem plane_average (M : BasedLattice A F 2) (j : ℕ)
    (χ : AddChar (R (e + j + 1)) ℂ) (P : A → A → A) (Pbar : κ → κ → κ)
    (hQ : ∀ x : Fin 2 → A, M.Q x = 2 * π ^ j * P (x 0) (x 1))
    (hP : ∀ a b : A, D.reduction (P a b) = Pbar (D.reduction a) (D.reduction b)) :
    M.gaussSum D (e + j + 1) χ = (Nat.card (Fin 2 → κ) : ℂ)⁻¹ *
      ∑ y : Fin 2 → κ, D.residueCharacter j χ (Pbar (y 0) (y 1)) := by
  classical
  let m := e + j + 1
  have hm : 0 < m := by dsimp [m]; omega
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  let f := residueVector D m hm
  let g := fun y : Fin 2 → κ => D.residueCharacter j χ (Pbar (y 0) (y 1))
  have hterm (z : Fin 2 → R m) : χ (M.levelQuadratic D m z) = g (f z) := by
    choose a ha using fun i => Ideal.Quotient.mk_surjective (z i)
    have hz : z = fun i => mk m (a i) := by ext i; exact (ha i).symm
    rw [hz, M.levelQuadratic_mk, hQ]
    rw [← D.residueCharacter_apply j χ (P (a 0) (a 1)), hP]
    rfl
  change (Nat.card (Fin 2 → R m) : ℂ)⁻¹ * ∑ z, χ (M.levelQuadratic D m z) = _
  simp_rw [hterm]
  exact average_comp_surjective f (residueVector_surjective D m hm) g

private theorem sum_fin_two (f : κ → κ → ℂ) :
    ∑ x : Fin 2 → κ, f (x 0) (x 1) = ∑ a : κ, ∑ b : κ, f a b := by
  calc
    _ = ∑ p : κ × κ, f p.1 p.2 :=
      Fintype.sum_equiv (finTwoArrowEquiv κ) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

/-- The normalized Gauss sum of a hyperbolic plane at scale j is 1/q for a
socle-primitive character modulo π^(e + j + 1). -/
theorem gaussSum_hyperbolicPlane (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ)
    (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (hyperbolicPlane (F := F) D j).gaussSum D (e + j + 1) χ = (q : ℂ)⁻¹ := by
  have h := plane_average D (hyperbolicPlane (F := F) D j) j χ
    (fun a b => a * b) (fun a b => a * b) (hyperbolicPlane_Q D j)
    (fun a b => map_mul D.reduction a b)
  rw [sum_fin_two (fun a b => D.residueCharacter j χ (a * b)),
    sum_residue_split _ (D.residueCharacter_ne_one j χ hχ)] at h
  have hc : Nat.card (Fin 2 → κ) = q ^ 2 := by simp only [Nat.card_fun, Nat.card_fin]
  rw [h, hc]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  push_cast
  field_simp [hq] <;> ring

local instance gaussBinarySignPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- The normalized Gauss sum at scale j is −1/q for the twisted plane with
trace-one residue parameter and a socle-primitive character modulo π^(e + j + 1). -/
theorem gaussSum_twistedPlane (j : ℕ) (τ : A)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1)
    (χ : AddChar (R (e + j + 1)) ℂ) (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (twistedPlane (F := F) D j τ).gaussSum D (e + j + 1) χ = -(q : ℂ)⁻¹ := by
  have h := plane_average D (twistedPlane (F := F) D j τ) j χ
    (fun a b => a * b + τ * (a + b) ^ 2)
    (fun a b => a * b + D.reduction τ * (a + b) ^ 2) (twistedPlane_Q D j τ)
    (fun a b => by simp only [map_add, map_mul, map_pow])
  rw [sum_fin_two (fun a b => D.residueCharacter j χ
      (a * b + D.reduction τ * (a + b) ^ 2)),
    sum_residue_twist _ (D.residueCharacter_ne_one j χ hχ) _
    (no_root_of_trace_one _ hτ)] at h
  have hc : Nat.card (Fin 2 → κ) = q ^ 2 := by simp only [Nat.card_fun, Nat.card_fin]
  rw [h, hc]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  push_cast
  field_simp [hq] <;> ring

private theorem norm_mem_of_factor (i j : ℕ) (hij : j < i) (c : A) :
    (2 : A) * π ^ i * c ∈ Ideal.span {π ^ (e + j + 1)} := by
  apply Ideal.mem_span_singleton.mpr
  have he : (2 : A) * π ^ i * c = π ^ (e + i) * ((D.twoUnit : A) * c) := by
    rw [D.two_eq, pow_add]
    ring
  rw [he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) _

/-- The normalized Gauss sum of a hyperbolic plane at scale i is one modulo
π^(e + j + 1) when j < i. -/
theorem gaussSum_hyperbolicPlane_of_lt (i j : ℕ) (hij : j < i)
    (χ : AddChar (R (e + j + 1)) ℂ) :
    (hyperbolicPlane (F := F) D i).gaussSum D (e + j + 1) χ = 1 := by
  apply gaussSum_eq_one_of_norm_mem
  intro x
  rw [hyperbolicPlane_Q]
  exact norm_mem_of_factor D i j hij _

/-- The normalized Gauss sum of a twisted plane at scale i is one modulo
π^(e + j + 1) when j < i. -/
theorem gaussSum_twistedPlane_of_lt (i j : ℕ) (hij : j < i) (τ : A)
    (χ : AddChar (R (e + j + 1)) ℂ) :
    (twistedPlane (F := F) D i τ).gaussSum D (e + j + 1) χ = 1 := by
  apply gaussSum_eq_one_of_norm_mem
  intro x
  rw [twistedPlane_Q]
  exact norm_mem_of_factor D i j hij _

/-- Scaling both coordinates by a square root of a nonzero value bijects
the fibre over one with the fibre over that value. -/
def binaryResidueFiberEquiv (P : κ × κ → κ)
    (hP : ∀ s x y, P (s * x, s * y) = s ^ 2 * P (x, y)) (c : κ) (hc : c ≠ 0) :
    {v : κ × κ // P v = 1} ≃ {v : κ × κ // P v = c} := by
  have hchar : ringChar κ = 2 := ringChar.eq κ 2
  have hs := FiniteField.isSquare_of_char_two hchar c
  let s := hs.choose
  have hsq : s ^ 2 = c := by simpa only [s, pow_two] using hs.choose_spec.symm
  have hs0 : s ≠ 0 := fun h => hc (by simpa [h] using hsq.symm)
  let E : (κ × κ) ≃ (κ × κ) :=
    (Equiv.mulLeft₀ s hs0).prodCongr (Equiv.mulLeft₀ s hs0)
  refine Equiv.subtypeEquiv E ?_
  rintro ⟨x, y⟩
  change P (x, y) = 1 ↔ P (s * x, s * y) = c
  rw [hP, hsq]
  exact ⟨fun h => by rw [h, mul_one], fun h =>
    mul_left_cancel₀ hc (h.trans (mul_one c).symm)⟩

/-- For either homogeneous binary norm in Lemma 7.6, the unnormalized
sum is the zero-fibre cardinal minus the one-fibre cardinal. -/
theorem sum_binaryResidue_eq_fiberDifference (P : κ × κ → κ)
    (hP : ∀ s x y, P (s * x, s * y) = s ^ 2 * P (x, y))
    (χ : AddChar κ ℂ) (hχ : χ ≠ 1) :
    ∑ v : κ × κ, χ (P v) =
      (Nat.card {v : κ × κ // P v = 0} : ℂ) -
        (Nat.card {v : κ × κ // P v = 1} : ℂ) := by
  classical
  have hsum : ∑ c : κ, χ c = 0 := by
    simpa using AddChar.sum_mulShift (1 : κ) (AddChar.IsPrimitive.of_ne_one hχ)
  have hnonzero : ∑ c ∈ Finset.univ.erase (0 : κ), χ c = -1 := by
    have h := Finset.sum_erase_add Finset.univ (fun c : κ => χ c) (Finset.mem_univ 0)
    rw [hsum, χ.map_zero_eq_one] at h
    linear_combination h
  have hterm (c : κ) : ∑ v : {v : κ × κ // P v = c}, χ (P v.val) =
      (Nat.card {v : κ × κ // P v = c} : ℂ) * χ c := by
    have hv (v : {v : κ × κ // P v = c}) : χ (P v.val) = χ c := congrArg χ v.property
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  calc
    _ = ∑ c : κ, ∑ v : {v : κ × κ // P v = c}, χ (P v.val) :=
      (Fintype.sum_fiberwise P (fun v => χ (P v))).symm
    _ = _ := by
      simp only [hterm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : κ))]
      simp only [χ.map_zero_eq_one, mul_one]
      rw [Finset.sum_congr rfl (fun c hc => by
        rw [← Nat.card_congr (binaryResidueFiberEquiv P hP c (Finset.ne_of_mem_erase hc))])]
      rw [← Finset.mul_sum, hnonzero, mul_neg_one, sub_eq_add_neg, add_comm]

theorem gaussSum_hyperbolicPlane_eq_fiberDifference (j : ℕ)
    (χ : AddChar (R (e + j + 1)) ℂ) (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (hyperbolicPlane (F := F) D j).gaussSum D (e + j + 1) χ =
      ((q : ℂ) ^ 2)⁻¹ *
        ((Nat.card {v : κ × κ // v.1 * v.2 = 0} : ℂ) -
          (Nat.card {v : κ × κ // v.1 * v.2 = 1} : ℂ)) := by
  rw [plane_average D (hyperbolicPlane (F := F) D j) j χ
    (fun a b => a * b) (fun a b => a * b) (hyperbolicPlane_Q D j)
    (fun a b => map_mul D.reduction a b)]
  have hc : Nat.card (Fin 2 → κ) = q ^ 2 := by simp only [Nat.card_fun, Nat.card_fin]
  rw [hc, Nat.cast_pow]
  congr 1
  trans ∑ v : κ × κ, D.residueCharacter j χ (v.1 * v.2)
  · exact Fintype.sum_equiv (finTwoArrowEquiv κ) _ _ (fun _ => rfl)
  · exact sum_binaryResidue_eq_fiberDifference (fun v => v.1 * v.2)
      (fun s x y => by ring) _ (D.residueCharacter_ne_one j χ hχ)

theorem gaussSum_twistedPlane_eq_fiberDifference (j : ℕ) (τ : A)
    (χ : AddChar (R (e + j + 1)) ℂ) (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (twistedPlane (F := F) D j τ).gaussSum D (e + j + 1) χ =
      ((q : ℂ) ^ 2)⁻¹ *
        ((Nat.card {v : κ × κ // v.1 * v.2 + D.reduction τ * (v.1 + v.2) ^ 2 = 0} : ℂ) -
          (Nat.card {v : κ × κ // v.1 * v.2 + D.reduction τ * (v.1 + v.2) ^ 2 = 1} : ℂ)) := by
  let P := fun v : κ × κ => v.1 * v.2 + D.reduction τ * (v.1 + v.2) ^ 2
  rw [plane_average D (twistedPlane (F := F) D j τ) j χ
    (fun a b => a * b + τ * (a + b) ^ 2) (fun a b => P (a, b)) (twistedPlane_Q D j τ)
    (fun a b => by simp only [P, map_add, map_mul, map_pow])]
  have hc : Nat.card (Fin 2 → κ) = q ^ 2 := by simp only [Nat.card_fun, Nat.card_fin]
  rw [hc, Nat.cast_pow]
  congr 1
  trans ∑ v : κ × κ, D.residueCharacter j χ (P v)
  · exact Fintype.sum_equiv (finTwoArrowEquiv κ) _ _ (fun _ => rfl)
  · exact sum_binaryResidue_eq_fiberDifference P (fun s x y => by dsimp [P]; ring)
      _ (D.residueCharacter_ne_one j χ hχ)

end LocalDensityMass.BasedLattice
