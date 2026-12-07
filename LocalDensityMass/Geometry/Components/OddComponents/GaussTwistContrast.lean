import LocalDensityMass.Invariants.GaussSumFunctoriality
import LocalDensityMass.Lattice.NormGroupValuationGap
import LocalDensityMass.Invariants.GaussNonvanishing
import Mathlib.Data.Finset.Sort

/-! The normalized Gauss sums at the least twist index in `prop:beta-all-relations`
differ, ruling out an integral Gram congruence. -/
noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n)

local instance gaussTwistContrastPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- The twist contrast using the two signs for the least-index planes. -/
theorem gaussSum_twist_contrast_of_binary_signs (T : Finset ℕ) (hT : T.Nonempty)
    (j : ℕ) (hj : j = T.min' hT) (hJ : j ∉ L.rescalingIndices D)
    (τ : A)
    (hHyperbolic : ∀ χ : AddChar (CongruenceRing D.uniformizer (D.ramificationIndex+j+1)) ℂ,
      IsSoclePrimitive D (D.ramificationIndex+j+1) χ →
      (hyperbolicPlane (F := F) D j).gaussSum D (D.ramificationIndex+j+1) χ =
        (Nat.card κ : ℂ)⁻¹)
    (hTwisted : ∀ χ : AddChar (CongruenceRing D.uniformizer (D.ramificationIndex+j+1)) ℂ,
      IsSoclePrimitive D (D.ramificationIndex+j+1) χ →
      (twistedPlane (F := F) D j τ).gaussSum D (D.ramificationIndex+j+1) χ =
        -(Nat.card κ : ℂ)⁻¹) :
    let tT : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
    ∃ χ : AddChar (CongruenceRing D.uniformizer (D.ramificationIndex+j+1)) ℂ,
      IsSoclePrimitive D (D.ramificationIndex+j+1) χ ∧
      L.gaussSum D (D.ramificationIndex+j+1) χ ≠ 0 ∧
      (multiHyperbolicSum D L tT).gaussSum D (D.ramificationIndex+j+1) χ =
        (Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ ∧
      (multiTwistedSum D L tT τ).gaussSum D (D.ramificationIndex+j+1) χ =
        -((Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ) ∧
      (multiHyperbolicSum D L tT).gaussSum D (D.ramificationIndex+j+1) χ ≠
        (multiTwistedSum D L tT τ).gaussSum D (D.ramificationIndex+j+1) χ := by
  classical
  let tT : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
  have hn := L.gauss_sum_ne_zero D (j+1) (by omega)
    (L.normGroup_valuation_ne_of_not_rescaling D j hJ)
  have hn' : ∃ χ : AddChar (CongruenceRing D.uniformizer (D.ramificationIndex+j+1)) ℂ,
      IsSoclePrimitive D (D.ramificationIndex+j+1) χ ∧
        L.gaussSum D (D.ramificationIndex+j+1) χ ≠ 0 := by
    exact Eq.mp (congrArg (fun m : ℕ =>
      ∃ χ : AddChar (CongruenceRing D.uniformizer m) ℂ,
        IsSoclePrimitive D m χ ∧ L.gaussSum D m χ ≠ 0)
      (Nat.add_assoc D.ramificationIndex j 1).symm) hn
  obtain ⟨χ,hχ,hG⟩ := hn'
  have hjT : j ∈ T := by
    rw [hj]
    exact T.min'_mem hT
  obtain ⟨a0,ha0⟩ := (T.orderIsoOfFin rfl).surjective ⟨j,hjT⟩
  have ht0 : tT a0 = j := congrArg Subtype.val ha0
  have hge (a : Fin T.card) : j ≤ tT a := by
    rw [hj]
    exact T.min'_le _ ((T.orderIsoOfFin rfl) a).property
  have hlt (a : Fin T.card) (ha : a ≠ a0) : j < tT a := by
    have hne : tT a ≠ j := by
      intro he
      apply ha
      apply (T.orderIsoOfFin rfl).injective
      apply Subtype.ext
      exact he.trans ht0.symm
    have := hge a
    omega
  have hh : (∏ a : Fin T.card, (hyperbolicPlane (F := F) D (tT a)).gaussSum
      D (D.ramificationIndex+j+1) χ) = (Nat.card κ : ℂ)⁻¹ := by
    calc
      _ = (hyperbolicPlane (F := F) D (tT a0)).gaussSum D
          (D.ramificationIndex+j+1) χ :=
        Finset.prod_eq_single a0
          (fun a _ ha => gaussSum_hyperbolicPlane_of_lt D (tT a) j (hlt a ha) χ)
          (fun ha => False.elim (ha (Finset.mem_univ a0)))
      _ = _ := by rw [ht0]; exact hHyperbolic χ hχ
  have ht : (∏ a : Fin T.card, (twistedPlane (F := F) D (tT a) τ).gaussSum
      D (D.ramificationIndex+j+1) χ) = -(Nat.card κ : ℂ)⁻¹ := by
    calc
      _ = (twistedPlane (F := F) D (tT a0) τ).gaussSum D
          (D.ramificationIndex+j+1) χ :=
        Finset.prod_eq_single a0
          (fun a _ ha => gaussSum_twistedPlane_of_lt D (tT a) j (hlt a ha) τ χ)
          (fun ha => False.elim (ha (Finset.mem_univ a0)))
      _ = _ := by rw [ht0]; exact hTwisted χ hχ
  have hf := gaussSum_orthogonalSum D L tT (D.ramificationIndex+j+1) χ τ
  have hH : (multiHyperbolicSum D L tT).gaussSum D (D.ramificationIndex+j+1) χ =
      (Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ := by
    rw [hf.1, hh, mul_comm]
  have hTw : (multiTwistedSum D L tT τ).gaussSum D (D.ramificationIndex+j+1) χ =
      -((Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ) := by
    rw [hf.2, ht]
    ring
  have hq : (Nat.card κ : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := κ)).ne'
  have hnonzero := mul_ne_zero (inv_ne_zero hq) hG
  refine ⟨χ,hχ,hG,hH,hTw,?_⟩
  rw [hH, hTw]
  intro he
  have hz : (2 : ℂ) * ((Nat.card κ : ℂ)⁻¹ *
      L.gaussSum D (D.ramificationIndex+j+1) χ) = 0 := by
    linear_combination he
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hnonzero) hz

/-- The unique minimum plane contributes the opposite signs; all higher factors are one. -/
theorem gaussSum_twist_contrast (T : Finset ℕ) (hT : T.Nonempty)
    (j : ℕ) (hj : j = T.min' hT) (hJ : j ∉ L.rescalingIndices D)
    (τ : A) (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    let tT : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
    ∃ χ : AddChar (CongruenceRing D.uniformizer (D.ramificationIndex+j+1)) ℂ,
      IsSoclePrimitive D (D.ramificationIndex+j+1) χ ∧
      L.gaussSum D (D.ramificationIndex+j+1) χ ≠ 0 ∧
      (multiHyperbolicSum D L tT).gaussSum D (D.ramificationIndex+j+1) χ =
        (Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ ∧
      (multiTwistedSum D L tT τ).gaussSum D (D.ramificationIndex+j+1) χ =
        -((Nat.card κ : ℂ)⁻¹ * L.gaussSum D (D.ramificationIndex+j+1) χ) ∧
      (multiHyperbolicSum D L tT).gaussSum D (D.ramificationIndex+j+1) χ ≠
        (multiTwistedSum D L tT τ).gaussSum D (D.ramificationIndex+j+1) χ :=
  gaussSum_twist_contrast_of_binary_signs D L T hT j hj hJ τ
    (gaussSum_hyperbolicPlane D j) (gaussSum_twistedPlane D j τ hτ)

/-- Distinct Gauss averages exclude an integral unit Gram isometry. -/
theorem no_integralIsometry_of_not_rescaling
    (T : Finset ℕ) (hT : T.Nonempty) (j : ℕ) (hj : j = T.min' hT)
    (hJ : j ∉ L.rescalingIndices D) (τ : A)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    let tT : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
    ¬ ∃ P : Matrix (Fin (n+2*T.card)) (Fin (n+2*T.card)) A,
      IsUnit P ∧ Pᵀ * (multiHyperbolicSum D L tT).gram * P =
        (multiTwistedSum D L tT τ).gram := by
  dsimp only
  obtain ⟨χ,_hχ,_hG,_hH,_hTw,hne⟩ := gaussSum_twist_contrast D L T hT j hj hJ τ hτ
  rintro ⟨P,hP,hGram⟩
  exact hne (gaussSum_of_integralIsometry D _ _ P hP hGram _ χ)

end LocalDensityMass.BasedLattice
