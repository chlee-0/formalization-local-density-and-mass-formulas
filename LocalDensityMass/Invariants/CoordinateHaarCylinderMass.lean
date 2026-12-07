import LocalDensityMass.Invariants.NormIndexFormula
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Additive Haar masses for the finite congruence quotients of the coordinate space. -/

noncomputable section

open scoped ENNReal
open Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace

namespace LocalDensityMass.Manuscript.Section07

/-- Normalized additive Haar gives the same mass to every fibre of a
surjective homomorphism to a finite additive group. -/
theorem normalizedAddHaar_fibre {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Finite Q]
    (red : G →+ Q) (hsurj : Surjective red)
    (hmeas : ∀ a : Q, MeasurableSet {x : G | red x = a}) (a : Q) :
    addHaarMeasure (⊤ : PositiveCompacts G) {x : G | red x = a} =
      (Nat.card Q : ℝ≥0∞)⁻¹ := by
  let μ := addHaarMeasure (⊤ : PositiveCompacts G)
  let fibre (b : Q) : Set G := {x | red x = b}
  have hconst (b : Q) : μ (fibre b) = μ (fibre a) := by
    obtain ⟨t, ht⟩ := hsurj (b - a)
    have hpre : (fun x : G => t + x) ⁻¹' fibre b = fibre a := by
      ext x
      change red (t + x) = b ↔ red x = a
      rw [map_add, ht]
      constructor
      · intro h
        exact add_left_cancel (h.trans (sub_add_cancel b a).symm)
      · intro h
        rw [h, sub_add_cancel]
    rw [← hpre, measure_preimage_add]
  have hdisj : Pairwise (Disjoint on fibre) := by
    intro b c hbc
    exact Set.disjoint_left.mpr fun _ hb hc => hbc (hb.symm.trans hc)
  have hwhole : (⋃ b, fibre b) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨red x, rfl⟩
  let := Fintype.ofFinite Q
  have hmass : μ (fibre a) * (Nat.card Q : ℝ≥0∞) = 1 := by
    calc
      μ (fibre a) * (Nat.card Q : ℝ≥0∞) = ∑' b, μ (fibre b) := by
        simp only [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
      _ = μ (⋃ b, fibre b) := (measure_iUnion hdisj hmeas).symm
      _ = 1 := by
        rw [hwhole]
        exact addHaarMeasure_self
  exact ENNReal.eq_inv_of_mul_eq_one_left hmass

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ) {d : ℕ}
  [TopologicalSpace (Fin d → A)] [IsTopologicalAddGroup (Fin d → A)]
  [CompactSpace (Fin d → A)] [T2Space (Fin d → A)]
  [MeasurableSpace (Fin d → A)] [BorelSpace (Fin d → A)]

/-- With total coordinate mass one, every coset of reduction modulo the
uniformizer to depth `r` has absolute mass `q^(-r*d)`. -/
theorem density_coordinateHaar_cylinder_mass (r : ℕ)
    (hmeas : ∀ a : Fin d → CongruenceRing D.uniformizer r,
      MeasurableSet {x : Fin d → A |
        (fun i => Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) (x i)) = a})
    (a : Fin d → CongruenceRing D.uniformizer r) :
    addHaarMeasure (⊤ : PositiveCompacts (Fin d → A))
      {x : Fin d → A | (fun i => Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) (x i)) = a} =
        ((Nat.card κ : ℝ≥0∞) ^ (r * d))⁻¹ := by
  let mk := Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r})
  let red : (Fin d → A) →+ (Fin d → CongruenceRing D.uniformizer r) :=
    ⟨⟨fun x i => mk (x i), funext fun _ => map_zero mk⟩,
      fun x y => funext fun i => map_add mk (x i) (y i)⟩
  have hsurj : Surjective red := by
    intro b
    choose x hx using fun i => Ideal.Quotient.mk_surjective (b i)
    exact ⟨x, funext hx⟩
  let := D.quotient_finite r
  have h := normalizedAddHaar_fibre red hsurj hmeas a
  rw [Nat.card_fun, Nat.card_fin, card_quotient_uniformizer_pow D, ← pow_mul, Nat.cast_pow] at h
  exact h

end LocalDensityMass.BasedLattice
