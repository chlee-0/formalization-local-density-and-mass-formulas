import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Dimension comparison for integral extensions in the finite-type dense-open argument. -/
noncomputable section
open Order
universe u v
namespace LocalDensityMass.IntegralExtensionDimension
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Lift the entire prime chain above its specified first prime, preserving
all contractions and the length. No faithful-inclusion premise is needed. -/
theorem lift_chain [Algebra.IsIntegral R S]
    (l : LTSeries (PrimeSpectrum R)) (P : Ideal S) [P.IsPrime]
    (hP : P.under R = l.head.asIdeal) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      L.head = (⟨P, inferInstance⟩ : PrimeSpectrum S) ∧
      List.map (PrimeSpectrum.comap (algebraMap R S)) L.toList = l.toList := by
  letI : P.LiesOver l.head.asIdeal := ⟨hP.symm⟩
  exact Ideal.exists_ltSeries_of_hasGoingUp l P

/-- Integrality contracts strict prime chains strictly, even for a noninjective map. -/
theorem dimension_le [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
  intro P Q hPQ
  exact Ideal.IsIntegral.under_lt_under hPQ

/-- Faithful integral inclusion lifts every finite chain, including the whole spectrum. -/
theorem dimension_ge [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  apply iSup_le
  intro l
  obtain ⟨P,-,hP,hcon⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := S) l.head.asIdeal (⊥ : Ideal S) (by
      change RingHom.ker (algebraMap R S) ≤ l.head.asIdeal
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp
        (FaithfulSMul.algebraMap_injective R S)]
      exact bot_le)
  letI := hP
  obtain ⟨L,hlen,-,-⟩ := lift_chain l P hcon
  exact hlen ▸ Order.LTSeries.length_le_krullDim L

/-- The dimension of the whole ring is unchanged by a faithful integral extension. -/
theorem dimension_eq [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R :=
  le_antisymm dimension_le dimension_ge

omit [Algebra R S] in
/-- An explicit injective integral ring map gives the same comparison, with its algebra. -/
theorem dimension_eq_of_map (f : R →+* S) (hf : Function.Injective f) (hi : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  letI := f.toAlgebra
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf
  letI : Algebra.IsIntegral R S := ⟨hi⟩
  exact dimension_eq

/-- An integral polynomial embedding fixes the dimension to its variable count.
Existence of this embedding is an explicit premise, not a normalization theorem. -/
theorem dimension_eq_of_polynomial_embedding {k : Type u} [Field k] [Algebra k S]
    (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] S)
    (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral) :
    ringKrullDim S = (n : WithBot ENat) := by
  rw [dimension_eq_of_map f.toRingHom hf hi]
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
end LocalDensityMass.IntegralExtensionDimension
