import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceSplitSign

/-!
The absolute-trace sign for an arbitrary GIVEN normalized full-polar basis.
The paired polynomial is the coordinated public formulation around the unchanged
private proof; both diagonal Q-values and the residual sign remain.
-/
noncomputable section
open scoped BigOperators
open Module

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
local instance {I : Type*} : DecidableEq I := Classical.decEq I

/-- The phase of ANY given full-polar symplectic basis is the existing integer
split sign. Dimension follows from the basis. The empty basis is included. -/
theorem character_pairedBasis_eq_splitSign (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ) (b : Basis (Fin r ⊕ Fin r) k V)
    (hee : ∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inr j)) = 0)
    (hff : ∀ i j, Q.polarBilin (b (Sum.inl i)) (b (Sum.inl j)) = 0)
    (hef : ∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0) :
    character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) =
      (ClassicalCriteria.FiniteQuadraticOrders.sign Q : ℂ) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  letI : DecidableEq (Fin r) := Classical.decEq (Fin r)
  have hdim : Module.finrank k V = 2 * r := by
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using
      Module.finrank_eq_card_basis b
  let C : ((Fin r → k) × (Fin r → k)) ≃ₗ[k] V :=
    (LinearEquiv.prodComm k (Fin r → k) (Fin r → k)).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin r) k k).symm.trans b.equivFun.symm)
  have hC (x y : Fin r → k) :
      C (x, y) = (∑ i, x i • b (Sum.inr i)) + ∑ i, y i • b (Sum.inl i) := by
    change b.equivFun.symm (Sum.elim y x) = _
    rw [b.equivFun_symm_apply, Fintype.sum_sum_type]
    exact add_comm _ _
  have hQ (x y : Fin r → k) : Q (C (x, y)) =
      ∑ i, (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2) := by
    rw [hC]
    exact fullPolar_quadratic_paired_sum Q (fun i => b (Sum.inr i))
      (fun i => b (Sum.inl i)) hee hff (by
        intro i j
        by_cases hij : i = j <;> simpa [hij] using hef i j) x y
  have hsum : (∑ v : V, character k (Q v)) =
      (Nat.card k : ℂ)^r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
    calc
      (∑ v : V, character k (Q v)) =
          ∑ z : (Fin r → k) × (Fin r → k), character k (Q (C z)) :=
        (C.toEquiv.sum_comp (fun v : V => character k (Q v))).symm
      _ = ∑ x : Fin r → k, ∑ y : Fin r → k, character k (Q (C (x, y))) :=
        Fintype.sum_prod_type _
      _ = ∑ x : Fin r → k, ∑ y : Fin r → k, character k
          (∑ i, (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        rw [hQ]
      _ = (Nat.card k : ℂ)^r * character k
          (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
        simpa only [one_mul, Fintype.card_fin] using
          sum_planes_of_ne_zero k (fun i => Q (b (Sum.inr i)))
            (fun i => Q (b (Sum.inl i))) (1 : k) one_ne_zero
  have hs : (∑ v : V, character k (Q v)) =
      (Nat.card k : ℂ)^r * (ClassicalCriteria.FiniteQuadraticOrders.sign Q : ℂ) := by
    simpa only [one_mul] using sum_quadratic_eq_splitSign Q hB r hdim (1 : k) one_ne_zero
  have hq : (Nat.card k : ℂ)^r ≠ 0 :=
    pow_ne_zero r (by exact_mod_cast (Nat.card_pos (α := k)).ne')
  exact mul_left_cancel₀ hq (hsum.symm.trans hs)

end LocalDensityMass.FiniteTrace

namespace LocalDensityMass.BasedLattice

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance {I : Type*} : DecidableEq I := Classical.decEq I
local instance finiteTraceGivenBasisPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- The manuscript's absolute-trace power for ANY given normalized
basis of the same even residual form, including its zero space. -/
theorem density_residualEven_character_pairedBasis_eq_splitSign (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (b : letI := L.residualModule D i
      Basis (Fin (L.residualDimension D i / 2) ⊕ Fin (L.residualDimension D i / 2))
        κ (L.Residual D i))
    (hee : letI := L.residualModule D i
      ∀ j l, (L.residualQuadratic D i).polarBilin (b (Sum.inr j)) (b (Sum.inr l)) = 0)
    (hff : letI := L.residualModule D i
      ∀ j l, (L.residualQuadratic D i).polarBilin (b (Sum.inl j)) (b (Sum.inl l)) = 0)
    (hef : letI := L.residualModule D i
      ∀ j l, (L.residualQuadratic D i).polarBilin (b (Sum.inr j)) (b (Sum.inl l)) =
        if j = l then 1 else 0) :
    letI := L.residualModule D i
    (-1 : ℂ) ^ (Algebra.trace (ZMod 2) κ
      (∑ j, L.residualQuadratic D i (b (Sum.inr j)) *
        L.residualQuadratic D i (b (Sum.inl j)))).val =
      (L.densityResidualSplitSign D i : ℂ) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : Module.finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2 * (L.residualDimension D i / 2)
    omega
  have hp : Even (Module.finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  simpa only [FiniteTrace.character_apply, densityResidualSplitSign] using
    FiniteTrace.character_pairedBasis_eq_splitSign (L.residualQuadratic D i) hB
      (L.residualDimension D i / 2) b hee hff hef

end LocalDensityMass.BasedLattice
