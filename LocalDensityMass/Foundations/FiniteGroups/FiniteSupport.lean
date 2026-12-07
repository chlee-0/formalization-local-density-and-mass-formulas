import LocalDensityMass.Geometry.Residual.ResidualLattice
import LocalDensityMass.Foundations.GroupSchemes.BaseRealization
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Finite support of the canonical residual spaces. An integral
scaled inverse Gram matrix gives a bound s+e. A determinant factorization
constructs such a bound without a Jordan-existence input. Identifying s with
the largest Jordan scale remains a separate comparison. -/

noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n)

/-- An integral matrix clearing denominators of the inverse Gram.
This certificate does not assume the residual-vanishing conclusion. -/
structure GramScaleBound (π : A) (s : ℕ) where
  numerator : Matrix (Fin n) (Fin n) A
  left_inverse : numerator * L.gram = π ^ s • (1 : Matrix (Fin n) (Fin n) A)

theorem gram_det_ne_zero : L.gram.det ≠ 0 := by
  intro hz
  apply L.generic_det_ne_zero
  change ((algebraMap A F).mapMatrix L.gram).det = 0
  rw [← RingHom.map_det, hz, map_zero]

theorem pairing_mulVec_divisible (π : A) (i : ℕ) (x : Fin n → A)
    (hx : x ∈ L.pairingLattice π i) (j : Fin n) : π ^ i ∣ (L.gram *ᵥ x) j := by
  have h := hx (Pi.single j 1)
  rw [L.h_symmetric.eq x (Pi.single j 1)] at h
  simpa only [BasedLattice.h, Matrix.toBilin'_apply', single_dotProduct, one_mul] using h

theorem pairing_scalar_of_bound {π : A} (hπ : π ≠ 0) {s i : ℕ}
    (C : L.GramScaleBound π s) (hi : s ≤ i) (x : Fin n → A)
    (hx : x ∈ L.pairingLattice π i) : ∃ y, x = π ^ (i - s) • y := by
  have he : ∀ j, ∃ y, (L.gram *ᵥ x) j = π ^ i * y := fun j =>
    L.pairing_mulVec_divisible π i x hx j
  choose y hy using he
  have hvec : L.gram *ᵥ x = π ^ i • y := by ext j; exact hy j
  have hm : π ^ s • x = π ^ i • (C.numerator *ᵥ y) := by
    calc
      π ^ s • x = (π ^ s • (1 : Matrix (Fin n) (Fin n) A)) *ᵥ x := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (C.numerator * L.gram) *ᵥ x := by rw [C.left_inverse]
      _ = C.numerator *ᵥ (L.gram *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = π ^ i • (C.numerator *ᵥ y) := by rw [hvec, Matrix.mulVec_smul]
  refine ⟨C.numerator *ᵥ y, ?_⟩
  ext j
  apply mul_left_cancel₀ (pow_ne_zero s hπ)
  have hp : π ^ i = π ^ s * π ^ (i - s) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  simpa only [Pi.smul_apply, smul_eq_mul, hp, mul_assoc] using congrFun hm j

variable [IsDiscreteValuationRing A]

theorem exists_gramScaleBound_with_valuation (π : A) (hπ : Irreducible π) :
    ∃ s, Nonempty (L.GramScaleBound π s) ∧
      IsDiscreteValuationRing.addVal A L.gram.det = (s : ℕ∞) := by
  obtain ⟨s, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    L.gram_det_ne_zero hπ
  refine ⟨s, ⟨⟨(↑u⁻¹ : A) • L.gram.adjugate, ?_⟩⟩, ?_⟩
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hu]
    simp
  · exact IsDiscreteValuationRing.addVal_def _ u hπ s hu

theorem exists_gramScaleBound (π : A) (hπ : Irreducible π) :
    ∃ s, Nonempty (L.GramScaleBound π s) := by
  obtain ⟨s, hC, _⟩ := L.exists_gramScaleBound_with_valuation π hπ
  exact ⟨s, hC⟩

variable {κ : Type*} [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : LocalDensityMass.DyadicBase A κ)

/-- The source high-index norm estimate; s is an inverse-Gram bound, not yet
identified with the largest Jordan scale. Strictness i>s+e is essential. -/
theorem pairing_norm_divisible_of_bound {s i : ℕ}
    (C : L.GramScaleBound D.uniformizer s) (hi : s + D.ramificationIndex < i)
    (x : Fin n → A) (hx : x ∈ L.pairingLattice D.uniformizer i) :
    (2 * D.uniformizer ^ (i + 1)) ∣ L.Q x := by
  obtain ⟨y, hy⟩ := L.pairing_scalar_of_bound D.uniformizer_irreducible.ne_zero C
    (by omega : s ≤ i) x hx
  obtain ⟨a, ha⟩ := hx y
  have hQ : D.uniformizer ^ (i + (i - s)) ∣ L.Q x := by
    refine ⟨a, ?_⟩
    calc
      L.Q x = L.h x x := rfl
      _ = L.h x (D.uniformizer ^ (i - s) • y) := by rw [← hy]
      _ = D.uniformizer ^ (i - s) * L.h x y := by simp
      _ = D.uniformizer ^ (i + (i - s)) * a := by rw [ha, pow_add]; ring
  apply dvd_trans ?_ hQ
  rw [D.two_eq, mul_assoc, ← pow_add]
  exact (D.twoUnit.isUnit.mul_left_dvd).mpr
    (pow_dvd_pow D.uniformizer (by omega))

theorem normLattice_eq_pairing_of_bound {s i : ℕ}
    (C : L.GramScaleBound D.uniformizer s) (hi : s + D.ramificationIndex < i) :
    L.normLattice D.uniformizer i = L.pairingLattice D.uniformizer i := by
  apply le_antisymm (L.normLattice_le_pairingLattice _ _) ?_
  intro x hx
  refine ⟨hx, dvd_trans ?_ (L.pairing_norm_divisible_of_bound D C hi x hx)⟩
  refine ⟨D.uniformizer, ?_⟩
  rw [pow_succ, mul_assoc]

/-- The normalized residual value vanishes whenever the norm has one
extra uniformizer factor. This comparison does not request an inverse-Gram bound. -/
theorem reducedIntegralQuadratic_zero_of_Q_divisible (i : ℕ)
    (x : L.normLattice D.uniformizer i)
    (hd : (2 * D.uniformizer^(i+1)) ∣ L.Q x) :
    L.reducedIntegralQuadratic D i x = 0 := by
  rw [← L.integralQValue_spec D.uniformizer i x, pow_succ, ← mul_assoc] at hd
  have hv := (mul_dvd_mul_iff_left (mul_ne_zero (by norm_num : (2 : A) ≠ 0)
    (pow_ne_zero i D.uniformizer_irreducible.ne_zero))).mp hd
  obtain ⟨a,ha⟩ := hv
  rw [L.reducedIntegralQuadratic_apply,ha,map_mul,D.reduction_uniformizer,zero_mul]

theorem integralQValue_uniformizer_dvd_of_bound {s i : ℕ}
    (C : L.GramScaleBound D.uniformizer s) (hi : s + D.ramificationIndex < i)
    (x : L.normLattice D.uniformizer i) :
    D.uniformizer ∣ L.integralQValue D.uniformizer i x := by
  have hd := L.pairing_norm_divisible_of_bound D C hi x x.property.1
  rw [← L.integralQValue_spec D.uniformizer i x, pow_succ, ← mul_assoc] at hd
  exact (mul_dvd_mul_iff_left (mul_ne_zero (by norm_num : (2 : A) ≠ 0)
    (pow_ne_zero i D.uniformizer_irreducible.ne_zero))).mp hd

theorem reducedIntegralQuadratic_zero_of_bound {s i : ℕ}
    (C : L.GramScaleBound D.uniformizer s) (hi : s + D.ramificationIndex < i)
    (x : L.normLattice D.uniformizer i) : L.reducedIntegralQuadratic D i x = 0 := by
  exact L.reducedIntegralQuadratic_zero_of_Q_divisible D i x
    (L.pairing_norm_divisible_of_bound D C hi x x.property.1)

theorem residual_subsingleton_of_bound {s i : ℕ}
    (C : L.GramScaleBound D.uniformizer s) (hi : s + D.ramificationIndex < i) :
    Subsingleton (L.Residual D i) :=
  L.residual_subsingleton_of_reduced_zero D i
    (L.reducedIntegralQuadratic_zero_of_bound D C hi)

/-- Intrinsic support: zero residual spaces and missing indices contribute
nothing. Its finiteness is proved below, not stored as a certificate. -/
def residualSupport : Set ℕ := {i | ¬Subsingleton (L.Residual D i)}

theorem residualSupport_subset_of_bound {s : ℕ}
    (C : L.GramScaleBound D.uniformizer s) :
    L.residualSupport D ⊆ Set.Iic (s + D.ramificationIndex) := by
  intro i hi
  by_contra hn
  exact hi (L.residual_subsingleton_of_bound D C (by simpa using hn))

/-- The determinant valuation is a proved bound; it is not asserted to equal
s_t, the largest Jordan scale. -/
theorem residual_bounded_by_det :
    ∃ d : ℕ, IsDiscreteValuationRing.addVal A L.gram.det = (d : ℕ∞) ∧
      ∀ i : ℕ, d + D.ramificationIndex < i → Subsingleton (L.Residual D i) := by
  obtain ⟨d, ⟨C⟩, hd⟩ := L.exists_gramScaleBound_with_valuation
    D.uniformizer D.uniformizer_irreducible
  exact ⟨d, hd, fun i hi => L.residual_subsingleton_of_bound D C hi⟩

theorem residualSupport_finite : (L.residualSupport D).Finite := by
  obtain ⟨s, ⟨C⟩⟩ := L.exists_gramScaleBound D.uniformizer D.uniformizer_irreducible
  exact (Set.finite_Iic (s + D.ramificationIndex)).subset
    (L.residualSupport_subset_of_bound D C)

def residualIndices : Finset ℕ := (L.residualSupport_finite D).toFinset

@[simp] theorem mem_residualIndices (i : ℕ) :
    i ∈ L.residualIndices D ↔ ¬Subsingleton (L.Residual D i) := by
  simp [residualIndices, residualSupport]

def residualDimension (i : ℕ) : ℕ :=
  letI := L.residualModule D i
  Module.finrank κ (L.Residual D i)

theorem residualDimension_zero_iff (i : ℕ) :
    L.residualDimension D i = 0 ↔ Subsingleton (L.Residual D i) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  exact Module.finrank_zero_iff (R := κ) (M := L.Residual D i)

theorem mem_residualIndices_iff_dimension_pos (i : ℕ) :
    i ∈ L.residualIndices D ↔ 0 < L.residualDimension D i := by
  rw [L.mem_residualIndices, ← L.residualDimension_zero_iff]
  omega

/-- Only positive even residual spaces contribute to the source c. -/
def evenResidualIndices : Finset ℕ :=
  (L.residualIndices D).filter (fun i => Even (L.residualDimension D i))

def oddResidualIndices : Finset ℕ :=
  (L.residualIndices D).filter (fun i => Odd (L.residualDimension D i))

def evenResidualCount : ℕ := (L.evenResidualIndices D).card

@[simp] theorem mem_evenResidualIndices (i : ℕ) :
    i ∈ L.evenResidualIndices D ↔
      0 < L.residualDimension D i ∧ Even (L.residualDimension D i) := by
  simp [evenResidualIndices, L.mem_residualIndices_iff_dimension_pos]

@[simp] theorem mem_oddResidualIndices (i : ℕ) :
    i ∈ L.oddResidualIndices D ↔
      0 < L.residualDimension D i ∧ Odd (L.residualDimension D i) := by
  simp [oddResidualIndices, L.mem_residualIndices_iff_dimension_pos]

end LocalDensityMass.BasedLattice
