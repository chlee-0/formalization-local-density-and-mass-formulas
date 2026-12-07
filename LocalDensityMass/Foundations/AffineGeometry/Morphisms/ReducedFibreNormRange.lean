import LocalDensityMass.Lattice.NormLatticeAdaptedBasisExists
import LocalDensityMass.Lattice.UnramifiedLatticeBaseChange
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Base change of the norm lattice to an arbitrary flat A-algebra R with
reduced special fibre R/(π). The Gram matrix is mapped coefficientwise to R.
Flatness makes π regular. The proof uses the adapted basis,
cancellation of π and the two-coordinate parity recursion, with no domain,
fraction field or injectivity hypothesis on A → R. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.BasedLattice

section ScalarGram
variable {A F : Type*} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (R : Type*) [CommRing R] [Algebra A R]

/-- The Gram, mapped coefficientwise to the receiving ring R. -/
def scalarGram : LinearMap.BilinForm R (Fin n → R) :=
  (L.gram.map (algebraMap A R)).toBilin'

variable {R}

theorem Q_eq_h (x : Fin n → A) : L.Q x = L.h x x := rfl

theorem scalarGram_symm (x y : Fin n → R) :
    L.scalarGram R x y = L.scalarGram R y x := by
  exact (matrix_bilin_symmetric _ (L.gram_symmetric.map (algebraMap A R))).eq x y

/-- Every Gram coefficient is retained under the coefficient map. -/
theorem scalarGram_map (x y : Fin n → A) :
    L.scalarGram R (fun k => algebraMap A R (x k)) (fun k => algebraMap A R (y k)) =
      algebraMap A R (L.h x y) := by
  simp [scalarGram, h, Matrix.toBilin'_apply, map_sum, map_mul]

theorem scalarGram_add_self (x y : Fin n → R) :
    L.scalarGram R (x + y) (x + y) =
      L.scalarGram R x x + L.scalarGram R y y + 2 * L.scalarGram R x y := by
  simp only [map_add, LinearMap.add_apply]
  rw [L.scalarGram_symm y x]
  ring

private theorem single_eq_map (j : Fin n) :
    (Pi.single j (1 : R) : Fin n → R) =
      fun k => algebraMap A R ((Pi.single j (1 : A) : Fin n → A) k) := by
  ext k
  simp [Pi.single_apply]

private theorem eq_sum_single (y : Fin n → R) :
    y = ∑ j, y j • (Pi.single j (1 : R) : Fin n → R) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Pairing-lattice vectors satisfy the mapped pairing condition against
every receiving vector. -/
theorem scalarGram_pairing_of_mem (π : A) (i : ℕ) (x : Fin n → A)
    (hx : x ∈ L.pairingLattice π i) (y : Fin n → R) :
    algebraMap A R π ^ i ∣ L.scalarGram R (fun k => algebraMap A R (x k)) y := by
  rw [eq_sum_single y, map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_smul, smul_eq_mul, single_eq_map (A := A) j, L.scalarGram_map]
  have hd := map_dvd (algebraMap A R) (hx (Pi.single j 1))
  rw [map_pow] at hd
  exact dvd_mul_of_dvd_right hd _

/-- Cross terms of vectors satisfying the mapped pairing condition lie in 2p. -/
theorem scalarGram_sum_congruence {ι : Type*} (p : R) (s : Finset ι)
    (z : ι → Fin n → R) (hz : ∀ a y, p ∣ L.scalarGram R (z a) y) :
    2 * p ∣ L.scalarGram R (∑ a ∈ s, z a) (∑ a ∈ s, z a) -
      ∑ a ∈ s, L.scalarGram R (z a) (z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha hs =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, L.scalarGram_add_self]
    have hd := mul_dvd_mul_left 2 (hz a (∑ b ∈ s, z b))
    convert dvd_add hs hd using 1
    ring

/-! The pairing equation kernel, with the mapped Gram on R. -/

private theorem pairing_mem_iff_single (π : A) (i : ℕ) (x : Fin n → A) :
    x ∈ L.pairingLattice π i ↔ ∀ j, π ^ i ∣ L.h x (Pi.single j 1) := by
  constructor
  · exact fun hx j => hx (Pi.single j 1)
  · intro hx y
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : A) := by
      ext j
      simp [Pi.single_apply, mul_ite]
    rw [hy, map_sum]
    exact Finset.dvd_sum (fun j _ => by
      simpa only [map_smul, smul_eq_mul] using dvd_mul_of_dvd_right (hx j) (y j))

private def pairingColumnMap : (Fin n → A) →ₗ[A] (Fin n → A) :=
  LinearMap.pi (fun j => L.h.flip (Pi.single j 1))

private def pairingEquationMap (π : A) (i : ℕ) :
    ((Fin n → A) × (Fin n → A)) →ₗ[A] (Fin n → A) :=
  (L.pairingColumnMap).comp (LinearMap.fst A _ _) -
    (π ^ i) • LinearMap.snd A _ _

private def pairingKernelProjection (π : A) (i : ℕ) :
    LinearMap.ker (L.pairingEquationMap π i) →ₗ[A] L.pairingLattice π i where
  toFun p := ⟨p.val.1, (L.pairing_mem_iff_single π i p.val.1).mpr (by
    intro j
    refine ⟨p.val.2 j, ?_⟩
    have hp := congrFun p.property j
    change L.h p.val.1 (Pi.single j 1) - π ^ i * p.val.2 j = 0 at hp
    exact sub_eq_zero.mp hp)⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

private def pairingTensorCoordinates :
    R ⊗[A] ((Fin n → A) × (Fin n → A)) ≃ₗ[R] ((Fin n → R) × (Fin n → R)) :=
  (TensorProduct.prodRight A R R (Fin n → A) (Fin n → A)).trans
    ((L.scalarCoordinates (O := R)).prodCongr (L.scalarCoordinates (O := R)))

private theorem scalarGram_single_tmul (r : R) (x : Fin n → A) (j : Fin n) :
    L.scalarGram R (L.scalarCoordinates (r ⊗ₜ[A] x)) (Pi.single j 1) =
      r * algebraMap A R (L.h x (Pi.single j 1)) := by
  have hx : L.scalarCoordinates (r ⊗ₜ[A] x) = r • (fun k => algebraMap A R (x k)) := by
    ext k
    simp [scalarCoordinates_tmul, smul_eq_mul, mul_comm]
  rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul, single_eq_map (A := A) j,
    L.scalarGram_map]

private theorem pairing_tensor_equation (π : A) (i : ℕ)
    (w : R ⊗[A] ((Fin n → A) × (Fin n → A))) (j : Fin n) :
    L.scalarCoordinates (AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i) w) j =
      L.scalarGram R (L.pairingTensorCoordinates w).1 (Pi.single j 1) -
        algebraMap A R π ^ i * (L.pairingTensorCoordinates w).2 j := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
    rw [ha, hb]
    ring
  | tmul r p =>
    rcases p with ⟨x, y⟩
    simp only [AlgebraTensorModule.lTensor_tmul, pairingTensorCoordinates,
      LinearEquiv.trans_apply, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply]
    rw [L.scalarGram_single_tmul r x j]
    simp only [scalarCoordinates_tmul]
    change algebraMap A R (L.h x (Pi.single j 1) - π ^ i * y j) * r =
      r * algebraMap A R (L.h x (Pi.single j 1)) -
        algebraMap A R π ^ i * (algebraMap A R (y j) * r)
    simp only [map_sub, map_mul, map_pow]
    ring

private theorem pairing_projection_tensor_coordinates (π : A) (i : ℕ)
    (z : R ⊗[A] LinearMap.ker (L.pairingEquationMap π i)) (j : Fin n) :
    L.scalarSubmoduleMap (L.pairingLattice π i)
        ((L.pairingKernelProjection π i).baseChange R z) j =
      (L.pairingTensorCoordinates
        (AlgebraTensorModule.lTensor R R
          (LinearMap.ker (L.pairingEquationMap π i)).subtype z)).1 j := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, Prod.fst_add, ha, hb]
  | tmul r p => rfl

/-- Flat base change of the pairing lattice, stated with the mapped Gram
on R. No domain, fraction field or injectivity of A → R is assumed. -/
theorem scalarGram_pairing_range_of_flat [Module.Flat A R] (π : A) (i : ℕ)
    (x : Fin n → R) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) (L.pairingLattice π i)) ↔
      ∀ y, algebraMap A R π ^ i ∣ L.scalarGram R x y := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ y
    induction w using TensorProduct.induction_on generalizing y with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply]
      exact dvd_add (ha y) (hb y)
    | tmul r v =>
      have he : L.scalarSubmoduleMap (O := R) (L.pairingLattice π i) (r ⊗ₜ[A] v) =
          r • (fun k => algebraMap A R (v.val k)) := by
        ext k
        simp [scalarSubmoduleMap_tmul, mul_comm]
      rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right (L.scalarGram_pairing_of_mem π i v.val v.property y) r
  · intro hx
    have hb : ∀ j, algebraMap A R π ^ i ∣ L.scalarGram R x (Pi.single j 1) :=
      fun j => hx _
    choose y hy using hb
    let w : R ⊗[A] ((Fin n → A) × (Fin n → A)) :=
      (L.pairingTensorCoordinates).symm (x, y)
    have hxy : L.pairingTensorCoordinates w = (x, y) :=
      (L.pairingTensorCoordinates).apply_symm_apply (x, y)
    have hw : AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i) w = 0 := by
      apply (L.scalarCoordinates (O := R)).injective
      rw [map_zero]
      ext j
      rw [L.pairing_tensor_equation π i w j, hxy]
      exact sub_eq_zero.mpr (hy j)
    have hk : w ∈ LinearMap.ker
        (AlgebraTensorModule.lTensor R R (L.pairingEquationMap π i)) := hw
    rw [Module.Flat.ker_lTensor_eq R R (L.pairingEquationMap π i)] at hk
    obtain ⟨z, hz⟩ := hk
    refine ⟨(L.pairingKernelProjection π i).baseChange R z, ?_⟩
    ext j
    rw [L.pairing_projection_tensor_coordinates π i z j, hz, hxy]
end ScalarGram

section ReducedFibre
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  {R : Type*} [CommRing R] [Algebra A R]
local notation "pR" => algebraMap A R D.uniformizer
local notation "coeff" => algebraMap A R

private abbrev rfCoeffValue (a : A) : ℕ∞ :=
  DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))

private theorem rfCoeff_value_unit (u : Aˣ) (p : ℕ) :
    rfCoeffValue D ((u : A) * D.uniformizer ^ p) = (p : ℕ∞) := by
  dsimp only [rfCoeffValue]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, DVR.idealExponent_span_pow]

private theorem rfCoeff_value_ge (T : ℕ) (a : A) :
    (T : ℕ∞) ≤ rfCoeffValue D a ↔ D.uniformizer ^ T ∣ a := by
  dsimp only [rfCoeffValue]
  rw [← DVR.idealExponent_span_pow D.uniformizer D.uniformizer_irreducible T,
    DVR.idealExponent_le_iff, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton]

private theorem rfCoeff_bounded_unit (T : ℕ) (u : Aˣ) (p : ℕ) :
    (min (rfCoeffValue D ((u : A) * D.uniformizer ^ p)) (T : ℕ∞)).toNat = min p T := by
  rw [rfCoeff_value_unit D u p]
  by_cases hp : p ≤ T
  · have hc : (p : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hp
    simp [min_eq_left hp, min_eq_left hc]
  · have ht : T ≤ p := by omega
    have hc : (T : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast ht
    simp [min_eq_right ht, min_eq_right hc]

/-- Reducedness of R/(π) reflects square divisibility by π. -/
theorem reducedFibre_pi_dvd_sq_iff
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (x : R) :
    pR ∣ x ^ 2 ↔ pR ∣ x := by
  let I : Ideal R := Ideal.span ({pR} : Set R)
  haveI : IsReduced (R ⧸ I) := hred
  constructor
  · intro hx
    have hs : (Ideal.Quotient.mk I x) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr hx
    have hz : Ideal.Quotient.mk I x = 0 := eq_zero_of_pow_eq_zero hs
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  · rintro ⟨z, rfl⟩
    exact ⟨pR * z ^ 2, by ring⟩

/-- The two-term criterion at every power, from regular π and reduced R/(π).
One recursion step swaps the two unit coefficients. -/
theorem reducedFibre_twoTerm_divisibility (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R)))
    (k : ℕ) (u v : Aˣ) (x y : R) :
    pR ^ k ∣ coeff (u : A) * x ^ 2 + pR * coeff (v : A) * y ^ 2 ↔
      pR ^ ((k + 1) / 2) ∣ x ∧ pR ^ (k / 2) ∣ y := by
  induction k generalizing u v x y with
  | zero => simp
  | succ k ih =>
    have he : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
    constructor
    · intro h
      have hsum : pR ∣ coeff (u : A) * x ^ 2 + pR * coeff (v : A) * y ^ 2 := by
        apply dvd_trans ?_ h
        exact ⟨pR ^ k, by rw [pow_succ]; ring⟩
      have htail : pR ∣ pR * coeff (v : A) * y ^ 2 :=
        ⟨coeff (v : A) * y ^ 2, by ring⟩
      have hux : pR ∣ coeff (u : A) * x ^ 2 := by
        convert dvd_sub hsum htail using 1 <;> ring
      have hx2 : pR ∣ x ^ 2 := by
        obtain ⟨w, hw⟩ := hux
        have hu : coeff (↑(u⁻¹) : A) * coeff (u : A) = 1 := by
          rw [← map_mul]
          simp
        refine ⟨coeff (↑(u⁻¹) : A) * w, ?_⟩
        calc
          x ^ 2 = (coeff (↑(u⁻¹) : A) * coeff (u : A)) * x ^ 2 := by rw [hu, one_mul]
          _ = coeff (↑(u⁻¹) : A) * (coeff (u : A) * x ^ 2) := by ring
          _ = coeff (↑(u⁻¹) : A) * (pR * w) := by rw [hw]
          _ = pR * (coeff (↑(u⁻¹) : A) * w) := by ring
      obtain ⟨x1, hx⟩ := (reducedFibre_pi_dvd_sq_iff D hred x).mp hx2
      have hc : pR ^ k ∣ coeff (v : A) * y ^ 2 + pR * coeff (u : A) * x1 ^ 2 := by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, hp.left ?_⟩
        calc
          pR * (coeff (v : A) * y ^ 2 + pR * coeff (u : A) * x1 ^ 2) =
              coeff (u : A) * x ^ 2 + pR * coeff (v : A) * y ^ 2 := by rw [hx]; ring
          _ = pR ^ (k + 1) * w := hw
          _ = pR * (pR ^ k * w) := by rw [pow_succ]; ring
      obtain ⟨hy, hx1⟩ := (ih v u y x1).mp hc
      refine ⟨?_, hy⟩
      obtain ⟨z, hz⟩ := hx1
      refine ⟨z, ?_⟩
      rw [hx, hz, he, pow_succ]
      ring
    · rintro ⟨hx, hy⟩
      obtain ⟨z, hz⟩ := hx
      let x1 : R := pR ^ (k / 2) * z
      have hx : x = pR * x1 := by rw [hz, he, pow_succ]; dsimp only [x1]; ring
      have hx1 : pR ^ (k / 2) ∣ x1 := ⟨z, rfl⟩
      have hc := (ih v u y x1).mpr ⟨hy, hx1⟩
      obtain ⟨w, hw⟩ := hc
      refine ⟨w, ?_⟩
      calc
        coeff (u : A) * x ^ 2 + pR * coeff (v : A) * y ^ 2 =
            pR * (coeff (v : A) * y ^ 2 + pR * coeff (u : A) * x1 ^ 2) := by rw [hx]; ring
        _ = pR * (pR ^ k * w) := by rw [hw]
        _ = pR ^ (k + 1) * w := by rw [pow_succ]; ring

/-- The one-term criterion includes k=0 and the omitted second coordinate. -/
theorem reducedFibre_oneTerm_divisibility (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (k : ℕ) (u : Aˣ) (x : R) :
    pR ^ k ∣ coeff (u : A) * x ^ 2 ↔ pR ^ ((k + 1) / 2) ∣ x := by
  simpa using reducedFibre_twoTerm_divisibility D hp hred k u 1 x 0

/-- π cancellation from regularity alone; no domain is used. -/
theorem reducedFibre_power_shift (hp : IsRegular pR) (T p : ℕ) (z : R) :
    pR ^ T ∣ pR ^ p * z ↔ pR ^ (T - p) ∣ z := by
  by_cases hpT : p ≤ T
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpT
    rw [Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, (hp.pow p).left ?_⟩
      change pR ^ p * z = pR ^ p * (pR ^ d * w)
      rw [hw, pow_add, mul_assoc]
    · rintro ⟨w, rfl⟩
      exact ⟨w, by rw [pow_add]; ring⟩
  · have ht : T ≤ p := by omega
    have hd : pR ^ T ∣ pR ^ p * z := dvd_mul_of_dvd_left (pow_dvd_pow pR ht) z
    simp [Nat.sub_eq_zero_of_le ht, hd]

private theorem rf_threshold (i : ℕ) (z : R) :
    (2 * pR ^ i) ∣ z ↔ pR ^ (D.ramificationIndex + i) ∣ z := by
  have he : (2 : R) * pR ^ i =
      coeff (D.twoUnit : A) * pR ^ (D.ramificationIndex + i) := by
    calc
      (2 : R) * pR ^ i = coeff ((2 : A) * D.uniformizer ^ i) := by
        simp only [map_mul, map_ofNat, map_pow]
      _ = coeff ((D.twoUnit : A) * D.uniformizer ^ (D.ramificationIndex + i)) := by
        congr 1
        rw [D.two_eq, pow_add]
        ring
      _ = coeff (D.twoUnit : A) * pR ^ (D.ramificationIndex + i) := by
        rw [map_mul, map_pow]
  rw [he, IsUnit.mul_left_dvd (D.twoUnit.isUnit.map (algebraMap A R))]

private theorem rf_unit_power_term (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (T p : ℕ) (u : Aˣ) (x : R) :
    pR ^ T ∣ x ^ 2 * coeff ((u : A) * D.uniformizer ^ p) ↔
      pR ^ ((T - p + 1) / 2) ∣ x := by
  have he : x ^ 2 * coeff ((u : A) * D.uniformizer ^ p) =
      pR ^ p * (coeff (u : A) * x ^ 2) := by
    simp only [map_mul, map_pow]
    ring
  rw [he, reducedFibre_power_shift D hp, reducedFibre_oneTerm_divisibility D hp hred]

private theorem rf_scalar_term (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (T : ℕ) (a : A) (x : R) :
    pR ^ T ∣ x ^ 2 * coeff a ↔
      pR ^ ((T - (min (rfCoeffValue D a) (T : ℕ∞)).toNat + 1) / 2) ∣ x := by
  by_cases ha : a = 0
  · subst a
    simp [rfCoeffValue, DVR.idealExponent_bot]
  · obtain ⟨p, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha D.uniformizer_irreducible
    rw [hu, rfCoeff_bounded_unit D]
    have ht : T - min p T = T - p := by omega
    rw [ht]
    exact rf_unit_power_term D hp hred T p u x

private theorem rf_pair_terms (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (T : ℕ) (a b : A) (x y : R)
    (ho : rfCoeffValue D a < (T : ℕ∞) → rfCoeffValue D b < (T : ℕ∞) →
      rfCoeffValue D a ≤ rfCoeffValue D b)
    (hpar : rfCoeffValue D a < (T : ℕ∞) → rfCoeffValue D b < (T : ℕ∞) →
      (min (rfCoeffValue D a) (T : ℕ∞)).toNat % 2 ≠
        (min (rfCoeffValue D b) (T : ℕ∞)).toNat % 2) :
    pR ^ T ∣ x ^ 2 * coeff a + y ^ 2 * coeff b ↔
      pR ^ T ∣ x ^ 2 * coeff a ∧ pR ^ T ∣ y ^ 2 * coeff b := by
  by_cases ha : rfCoeffValue D a < (T : ℕ∞)
  · by_cases hb : rfCoeffValue D b < (T : ℕ∞)
    · have ha0 : a ≠ 0 := by
        intro hz
        simpa [hz, rfCoeffValue] using ha
      have hb0 : b ≠ 0 := by
        intro hz
        simpa [hz, rfCoeffValue] using hb
      obtain ⟨p, u, hu⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 D.uniformizer_irreducible
      obtain ⟨r, v, hv⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 D.uniformizer_irreducible
      have hpa : p < T := by
        have h := ha
        rw [hu, rfCoeff_value_unit D] at h
        exact_mod_cast h
      have hrb : r < T := by
        have h := hb
        rw [hv, rfCoeff_value_unit D] at h
        exact_mod_cast h
      have hpr : p ≤ r := by
        have h := ho ha hb
        rw [hu, hv, rfCoeff_value_unit D, rfCoeff_value_unit D] at h
        exact_mod_cast h
      have hpr2 : p % 2 ≠ r % 2 := by
        have h := hpar ha hb
        rw [hu, hv, rfCoeff_bounded_unit D, rfCoeff_bounded_unit D,
          min_eq_left hpa.le, min_eq_left hrb.le] at h
        exact h
      let j : ℕ := (r - p) / 2
      have hj : r = p + 2 * j + 1 := by dsimp only [j]; omega
      have hpow : pR ^ r = pR ^ p * (pR ^ j) ^ 2 * pR := by
        rw [hj, pow_add, pow_add, pow_one, show 2 * j = j * 2 by omega, pow_mul]
      have hf : x ^ 2 * coeff a + y ^ 2 * coeff b =
          pR ^ p * (coeff (u : A) * x ^ 2 + pR * coeff (v : A) * (pR ^ j * y) ^ 2) := by
        rw [hu, hv]
        simp only [map_mul, map_pow]
        rw [hpow]
        ring
      have he : (T - p) / 2 - j = (T - r + 1) / 2 := by omega
      calc
        pR ^ T ∣ x ^ 2 * coeff a + y ^ 2 * coeff b ↔
            pR ^ (T - p) ∣ coeff (u : A) * x ^ 2 +
              pR * coeff (v : A) * (pR ^ j * y) ^ 2 := by
          rw [hf, reducedFibre_power_shift D hp]
        _ ↔ pR ^ ((T - p + 1) / 2) ∣ x ∧ pR ^ ((T - r + 1) / 2) ∣ y := by
          rw [reducedFibre_twoTerm_divisibility D hp hred,
            reducedFibre_power_shift D hp, he]
        _ ↔ pR ^ T ∣ x ^ 2 * coeff a ∧ pR ^ T ∣ y ^ 2 * coeff b := by
          rw [hu, hv, rf_unit_power_term D hp hred, rf_unit_power_term D hp hred]
    · have hdA : D.uniformizer ^ T ∣ b :=
        (rfCoeff_value_ge D T b).mp (le_of_not_gt hb)
      have hdR : pR ^ T ∣ coeff b := by
        simpa only [map_pow] using map_dvd (algebraMap A R) hdA
      have hd : pR ^ T ∣ y ^ 2 * coeff b := dvd_mul_of_dvd_right hdR _
      constructor
      · intro h
        refine ⟨?_, hd⟩
        convert dvd_sub h hd using 1 <;> ring
      · exact fun h => dvd_add h.1 h.2
  · have hdA : D.uniformizer ^ T ∣ a :=
      (rfCoeff_value_ge D T a).mp (le_of_not_gt ha)
    have hdR : pR ^ T ∣ coeff a := by
      simpa only [map_pow] using map_dvd (algebraMap A R) hdA
    have hd : pR ^ T ∣ x ^ 2 * coeff a := dvd_mul_of_dvd_right hdR _
    constructor
    · intro h
      refine ⟨hd, ?_⟩
      convert dvd_sub h hd using 1 <;> ring
    · exact fun h => dvd_add h.1 h.2

private theorem rf_diagonal_test (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (x : Fin n → R) :
    pR^(D.ramificationIndex+i) ∣ ∑ a, x a^2*coeff (L.Q (v a : Fin n → A)) ↔
      ∀ a, pR^(D.ramificationIndex+i) ∣ x a^2*coeff (L.Q (v a : Fin n → A)) := by
  classical
  let f : Fin n → R := fun a => x a^2*coeff (L.Q (v a : Fin n → A))
  let s : Finset (Fin n) := Finset.univ.filter (fun a => a.val < 2)
  let t : Finset (Fin n) := Finset.univ.filter (fun a => ¬a.val < 2)
  have htail : ∀ a ∈ t, pR^(D.ramificationIndex+i) ∣ f a := by
    intro a ha
    have ha2 : 2 ≤ a.val := by
      have := (Finset.mem_filter.mp ha).2
      omega
    have hA := map_dvd (algebraMap A R) (hv.tail a ha2)
    have hR : (2*pR^i) ∣ coeff (L.Q (v a : Fin n → A)) := by
      simpa only [map_mul, map_ofNat, map_pow] using hA
    exact dvd_mul_of_dvd_right ((rf_threshold D i _).mp hR) _
  have ht : pR^(D.ramificationIndex+i) ∣ ∑ a ∈ t, f a := Finset.dvd_sum htail
  have hsplit : (∑ a ∈ s, f a)+(∑ a ∈ t, f a) = ∑ a, f a := by
    dsimp only [s, t]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val < 2 <;> simp [ha]
  have hcard : s.card ≤ 2 := by
    have hsub : s.image Fin.val ⊆ ({0, 1} : Finset ℕ) := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      have ha2 := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hi : Function.Injective (Fin.val : Fin n → ℕ) := fun a b h => Fin.ext h
    calc
      s.card = (s.image Fin.val).card := (Finset.card_image_of_injective s hi).symm
      _ ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  constructor
  · intro h
    have hs : pR^(D.ramificationIndex+i) ∣ ∑ a ∈ s, f a := by
      have h' : pR^(D.ramificationIndex+i) ∣ (∑ a ∈ s, f a)+(∑ a ∈ t, f a) := by
        rw [hsplit]
        exact h
      convert dvd_sub h' ht using 1 <;> ring
    have hhead : ∀ a ∈ s, pR^(D.ramificationIndex+i) ∣ f a := by
      rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with hz | ho | ht
      · have hz' : s = ∅ := Finset.card_eq_zero.mp hz
        simp [hz']
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ho
        simpa [ha] using hs
      · obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp ht
        have ha2 : a.val < 2 := by
          have ha : a ∈ s := by rw [hsab]; simp
          exact (Finset.mem_filter.mp ha).2
        have hb2 : b.val < 2 := by
          have hb : b ∈ s := by rw [hsab]; simp
          exact (Finset.mem_filter.mp hb).2
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hsum : pR^(D.ramificationIndex+i) ∣ f a+f b := by simpa [hsab, hab] using hs
        have hpair : pR^(D.ramificationIndex+i) ∣ f a ∧
            pR^(D.ramificationIndex+i) ∣ f b := by
          rcases (show (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) by omega) with h | h
          · exact (rf_pair_terms D hp hred (D.ramificationIndex+i) _ _ (x a) (x b)
              (hv.ordered a b h.1 h.2) (hv.parity a b h.1 h.2)).mp hsum
          · have hs' : pR^(D.ramificationIndex+i) ∣ f b+f a := by
              simpa [add_comm] using hsum
            exact ((rf_pair_terms D hp hred (D.ramificationIndex+i) _ _ (x b) (x a)
              (hv.ordered b a h.2 h.1) (hv.parity b a h.2 h.1)).mp hs').symm
        intro c hc
        have hc' : c = a ∨ c = b := by simpa [hsab] using hc
        rcases hc' with rfl | rfl
        · exact hpair.1
        · exact hpair.2
    intro a
    by_cases ha : a.val < 2
    · exact hhead a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    · exact htail a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  · intro h
    exact Finset.dvd_sum (fun a _ => h a)

private def rfScale (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i)) (a : Fin n) : A :=
  if a.val < 2 then D.uniformizer ^ ((D.ramificationIndex+i-
    (min (rfCoeffValue D (L.Q (v a : Fin n → A)))
      ((D.ramificationIndex+i : ℕ) : ℕ∞)).toNat+1)/2) else 1

private theorem rf_coordinates (hp : IsRegular pR)
    (hred : IsReduced (R ⧸ Ideal.span ({pR} : Set R))) (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (x : Fin n → R) :
    pR^(D.ramificationIndex+i) ∣ ∑ a, x a^2*coeff (L.Q (v a : Fin n → A)) ↔
      ∀ a, coeff (L.rfScale D i v a) ∣ x a := by
  rw [L.rf_diagonal_test D hp hred i v hv x]
  constructor
  · intro h a
    by_cases ha : a.val < 2
    · simpa only [rfScale, if_pos ha, map_pow] using
        (rf_scalar_term D hp hred (D.ramificationIndex+i)
          (L.Q (v a : Fin n → A)) (x a)).mp (h a)
    · simp only [rfScale, if_neg ha, map_one, one_dvd]
  · intro h a
    by_cases ha : a.val < 2
    · exact (rf_scalar_term D hp hred (D.ramificationIndex+i)
        (L.Q (v a : Fin n → A)) (x a)).mpr
          (by simpa only [rfScale, if_pos ha, map_pow] using h a)
    · have hA := map_dvd (algebraMap A R) (hv.tail a (by omega))
      have hR : (2*pR^i) ∣ coeff (L.Q (v a : Fin n → A)) := by
        simpa only [map_mul, map_ofNat, map_pow] using hA
      exact dvd_mul_of_dvd_right ((rf_threshold D i _).mp hR) _

private theorem rf_scaled_mem (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (a : Fin n) :
    L.rfScale D i v a • (v a : Fin n → A) ∈ L.normLattice D.uniformizer i := by
  rw [L.normLattice_eq_of_adapted D i v hv]
  exact Submodule.subset_span (Set.mem_range_self a)

/-- Flatness gives a regular image of π in R; no injectivity of A → R is used. -/
theorem reducedFibre_pi_isRegular [Module.Flat A R] : IsRegular pR := by
  have hs : IsSMulRegular R D.uniformizer :=
    Module.Flat.isSMulRegular_of_isRegular
      (IsRegular.of_ne_zero D.uniformizer_irreducible.ne_zero)
  have hl : IsLeftRegular pR := fun a b h => hs (by simpa only [Algebra.smul_def] using h)
  exact ⟨hl, fun a b h => hl (by simpa only [mul_comm] using h)⟩

/-- Mapped norm conditions: pairing against every receiving vector and the
quadratic value in 2π^i. -/
private def rfNormSubmodule (i : ℕ) : Submodule R (Fin n → R) where
  carrier := {x | (∀ y, pR ^ i ∣ L.scalarGram R x y) ∧ 2 * pR ^ i ∣ L.scalarGram R x x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun z => ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply]
      exact dvd_add (hx1 z) (hy1 z)
    · rw [L.scalarGram_add_self]
      exact dvd_add (dvd_add hx2 hy2) (mul_dvd_mul_left 2 (hx1 y))
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun z => ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right (hx1 z) c
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx2 c) c

/-- Lower-level domain-free endpoint. For a flat A-algebra R with reduced R/(π),
a receiving vector lies in the tensor image of the B_i exactly
when it satisfies the mapped pairing condition against every receiving vector and
its mapped quadratic value lies in 2π^i. No domain, fraction field, receiving
lattice, caller range law or injectivity of A → R is assumed. -/
theorem reducedFibre_normRange_iff [Module.Flat A R]
    (hred : IsReduced (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)))
    (i : ℕ) (x : Fin n → R) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) (L.normLattice D.uniformizer i)) ↔
      (∀ y, algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x y) ∧
        2 * algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x x := by
  classical
  have hp : IsRegular pR := reducedFibre_pi_isRegular D
  constructor
  · rintro ⟨w, rfl⟩
    change _ ∈ L.rfNormSubmodule D (R := R) i
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul s v =>
      have he : L.scalarSubmoduleMap (O := R) (L.normLattice D.uniformizer i) (s ⊗ₜ[A] v) =
          s • (fun k => coeff (v.val k)) := by
        ext k
        simp [scalarSubmoduleMap_tmul, mul_comm]
      rw [he]
      refine Submodule.smul_mem _ s (show _ ∧ _ from ⟨fun y => ?_, ?_⟩)
      · exact L.scalarGram_pairing_of_mem D.uniformizer i v.val v.property.1 y
      · rw [L.scalarGram_map, ← L.Q_eq_h]
        simpa only [map_mul, map_ofNat, map_pow] using map_dvd (algebraMap A R) v.property.2
  · rintro ⟨hpair, hQ⟩
    obtain ⟨w, hw⟩ := (L.scalarGram_pairing_range_of_flat D.uniformizer i x).mpr hpair
    obtain ⟨v, hv, _hord⟩ := L.exists_normAdaptedBasis D i
    let r : Fin n → R := fun a => (v.baseChange R).repr w a
    have hw' : (∑ a, r a ⊗ₜ[A] v a) = w := by
      simpa only [r, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one] using (v.baseChange R).sum_repr w
    let z : Fin n → Fin n → R := fun a k => coeff ((v a).val k) * r a
    have hz : (∑ a, z a) = x := by
      rw [← hw, ← hw', map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [scalarSubmoduleMap_tmul]
    have hzs (a : Fin n) : z a = r a • (fun k => coeff ((v a).val k)) := by
      ext k
      simp [z, mul_comm]
    have hzp (a : Fin n) (y : Fin n → R) : pR ^ i ∣ L.scalarGram R (z a) y := by
      rw [hzs a]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_right
        (L.scalarGram_pairing_of_mem D.uniformizer i (v a).val (v a).property y) _
    have hQa (a : Fin n) : L.scalarGram R (z a) (z a) =
        r a ^ 2 * coeff (L.Q (v a : Fin n → A)) := by
      rw [hzs a]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [L.scalarGram_map, L.Q_eq_h]
      ring
    have hdiag : pR^(D.ramificationIndex+i) ∣
        ∑ a, r a^2*coeff (L.Q (v a : Fin n → A)) := by
      apply (rf_threshold D i _).mp
      have hd := L.scalarGram_sum_congruence (pR ^ i) Finset.univ z hzp
      rw [hz] at hd
      simp only [hQa] at hd
      convert dvd_sub hQ hd using 1
      ring
    have hr := (L.rf_coordinates D hp hred i v hv r).mp hdiag
    choose y hy using hr
    let b : Fin n → L.normLattice D.uniformizer i := fun a =>
      ⟨L.rfScale D i v a • (v a : Fin n → A), L.rf_scaled_mem D i v hv a⟩
    refine ⟨∑ a, y a ⊗ₜ[A] b a, ?_⟩
    rw [← hz]
    ext j
    simp only [map_sum, Finset.sum_apply, scalarSubmoduleMap_tmul]
    apply Finset.sum_congr rfl
    intro a _
    change coeff (L.rfScale D i v a * (v a).val j) * y a = coeff ((v a).val j) * r a
    rw [hy a, map_mul]
    ring
end ReducedFibre
end LocalDensityMass.BasedLattice
