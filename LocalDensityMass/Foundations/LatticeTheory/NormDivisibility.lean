import LocalDensityMass.Foundations.GroupSchemes.GenericStalk

/-! The scalar divisibility step of the author's norm-linearization lemma,
at the same special-fibre generic localization. The adapted integral
basis and the physical norm-lattice tensor range remain separate obligations. -/
noncomputable section
open IsLocalRing
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)
local notation "pR" => algebraMap A Rₚ D.uniformizer
local notation "coeff" => algebraMap A Rₚ
include hm hq

/-- Reducedness of the quotient reflects square divisibility by pi. -/
theorem norm_pi_dvd_sq_iff (x : Rₚ) : pR ∣ x ^ 2 ↔ pR ∣ x := by
  let I : Ideal Rₚ := Ideal.span ({pR} : Set Rₚ)
  letI : IsReduced (Rₚ ⧸ I) := (L.specialPrime_normInputs D m hm q hq).2
  constructor
  · intro hx
    have hs : (Ideal.Quotient.mk I x) ^ 2 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr hx
    have hz : Ideal.Quotient.mk I x = 0 := eq_zero_of_pow_eq_zero hs
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  · rintro ⟨z, rfl⟩
    exact ⟨pR * z ^ 2, by ring⟩

/-- All powers in the source two-term criterion,using reduced quotient and
regular pi. One recursion step swaps the two unit coefficients. -/
theorem norm_twoTerm_divisibility (k : ℕ) (u v : Aˣ) (x y : Rₚ) :
    pR ^ k ∣ coeff (u : A) * x ^ 2 + pR * coeff (v : A) * y ^ 2 ↔
      pR ^ ((k + 1) / 2) ∣ x ∧ pR ^ (k / 2) ∣ y := by
  have hp : IsRegular pR := (L.specialPrime_normInputs D m hm q hq).1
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
      obtain ⟨x1, hx⟩ := (L.norm_pi_dvd_sq_iff D m hm q hq x).mp hx2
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
      let x1 : Rₚ := pR ^ (k / 2) * z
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

/-- The source one-term criterion includes k=0 and the omitted second coordinate. -/
theorem norm_oneTerm_divisibility (k : ℕ) (u : Aˣ) (x : Rₚ) :
    pR ^ k ∣ coeff (u : A) * x ^ 2 ↔ pR ^ ((k + 1) / 2) ∣ x := by
  simpa using L.norm_twoTerm_divisibility D m hm q hq k u 1 x 0

end LocalDensityMass.BasedLattice
