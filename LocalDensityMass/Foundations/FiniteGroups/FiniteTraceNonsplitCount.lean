import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceZeroCount
import LocalDensityMass.Lattice.FiniteTraceGivenBasis
import LocalDensityMass.Lattice.HyperbolicPairCount

/-! Exact nonsplit vector and pair counts for the same forms.
These supply a future orbit factor, not transitivity or a full group order. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.FiniteTrace
universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- All zero vectors in a nonsplit positive even-dimensional form.
In binary dimension this is exactly the zero vector. -/
theorem card_quadratic_zero_of_not_isSplit (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) (hr : 0 < r)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Nat.card {v : V // Q v = 0} =
      1 + (Nat.card k ^ (r - 1) - 1) * (Nat.card k ^ r + 1) := by
  classical
  cases r with
  | zero => omega
  | succ r =>
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    obtain ⟨b, C, hC, hee, hff, hef, hQ, hS, hc⟩ := card_quadratic_zero Q hB (r+1) hdim
    have hphase : character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = -1 := by
      simpa only [ClassicalCriteria.FiniteQuadraticOrders.sign, if_neg hns, Int.cast_neg,
        Int.cast_one] using character_pairedBasis_eq_splitSign Q hB (r+1) b hee hff hef
    rw [hphase] at hc
    let q : ℤ := Nat.card k
    let z : ℤ := Nat.card {v : V // Q v = 0}
    have hi : q*z = q^(2*(r+1)) + (q-1)*q^(r+1)*(-1:ℤ) := by
      dsimp [q,z]
      exact_mod_cast hc
    have hq0 : q ≠ 0 := by dsimp [q]; exact_mod_cast (Nat.card_pos (α := k)).ne'
    rw [show 2*(r+1) = (r+1)*2 by omega, pow_mul, pow_succ] at hi
    have hz : z = 1 + (q^r-1)*(q^(r+1)+1) := by
      apply mul_left_cancel₀ hq0
      rw [hi, pow_succ]
      ring
    have hp : 1 ≤ Nat.card k ^ r := by
      have h := pow_pos (Nat.card_pos (α := k)) r
      omega
    have hcast : ((Nat.card k ^ r - 1 : ℕ) : ℤ) = q^r-1 := by
      rw [Nat.cast_sub hp]
      simp only [Nat.cast_pow, Nat.cast_one, q]
    have hn : ((1 + (Nat.card k ^ r - 1) * (Nat.card k ^ (r+1) + 1) : ℕ) : ℤ) =
        1 + (q^r-1)*(q^(r+1)+1) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hcast, Nat.cast_add,
        Nat.cast_pow, Nat.cast_one]
    have hout : Nat.card {v : V // Q v = 0} =
        1 + (Nat.card k ^ r - 1) * (Nat.card k ^ (r+1) + 1) := by
      have hout := hz.trans hn.symm
      dsimp only [z] at hout
      exact_mod_cast hout
    simpa only [Nat.add_sub_cancel] using hout

/-- ALL nonzero singular vectors, not singular lines or an orbit.
Positive binary nonsplit forms give zero; no count or phase is input. -/
theorem card_nonzero_quadratic_zero_of_not_isSplit (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) (hr : 0 < r)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Nat.card {v : V // Q v = 0 ∧ v ≠ 0} =
      (Nat.card k ^ (r - 1) - 1) * (Nat.card k ^ r + 1) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  let Z := {v : V // Q v = 0}
  let z0 : Z := ⟨0,Q.map_zero⟩
  let e : {z : Z // z ≠ z0} ≃ {v : V // Q v = 0 ∧ v ≠ 0} :=
    { toFun := fun z => ⟨z.val.val,z.val.property,fun hz => z.property (Subtype.ext hz)⟩
      invFun := fun z => ⟨⟨z.val,z.property.1⟩,fun hz => z.property.2 (congrArg Subtype.val hz)⟩
      left_inv := by intro z; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; rfl }
  have hremove : Nat.card {z : Z // z ≠ z0} = Nat.card Z - 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← Nat.card_congr e, hremove]
  change Nat.card {v : V // Q v = 0} - 1 = _
  rw [card_quadratic_zero_of_not_isSplit Q hB r hdim hr hns]
  omega

end LocalDensityMass.FiniteTrace
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Exact nonzero-singular count on the same positive even nonsplit residual. -/
theorem density_residualNonsplit_nonzeroZero_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) (hpos : 0 < L.residualDimension D i)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card {v : L.Residual D i // L.residualQuadratic D i v = 0 ∧ v ≠ 0} =
      (Nat.card κ ^ (L.residualDimension D i / 2 - 1) - 1) *
        (Nat.card κ ^ (L.residualDimension D i / 2) + 1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : Module.finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = _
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
  exact FiniteTrace.card_nonzero_quadratic_zero_of_not_isSplit
    (L.residualQuadratic D i) hB _ hd (by omega) hns

/-- All ordered singular normalized pairs; binary nonsplit gives zero.
This is only the prospective orbit factor, not a transitivity or order claim. -/
theorem density_residualNonsplit_hyperbolicPair_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) (hpos : 0 < L.residualDimension D i)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card {p : L.Residual D i × L.Residual D i //
      L.residualQuadratic D i p.1 = 0 ∧ L.residualQuadratic D i p.2 = 0 ∧
      letI := L.residualModule D i
      (L.residualQuadratic D i).polarBilin p.1 p.2 = 1} =
      (Nat.card κ ^ (L.residualDimension D i / 2 - 1) - 1) *
        (Nat.card κ ^ (L.residualDimension D i / 2) + 1) *
        Nat.card κ ^ (L.residualDimension D i - 2) := by
  rw [L.density_residualEven_hyperbolicPair_card D i heven,
    L.density_residualNonsplit_nonzeroZero_card D i heven hpos hns]

end LocalDensityMass.BasedLattice
