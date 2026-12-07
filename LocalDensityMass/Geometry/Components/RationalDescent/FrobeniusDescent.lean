import LocalDensityMass.Foundations.GroupCentres.EtaleCenterDescent
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.StableIdealDescent

/-! Effective descent of coefficient-stable relations by finite-support
minimization. No finite-dimensionality or averaging by a group order. -/
noncomputable section
namespace LocalDensityMass.FrobeniusDescent

open LocalDensityMass.Foundations.ReductiveGroups

variable {K : Type*} [Field K] {ι : Type*}

/-- Apply the field coefficient map to a finitely supported relation. -/
def coefficients (σ : K →+* K) (x : ι →₀ K) : ι →₀ K :=
  StableIdealDescent.coefficients σ x

@[simp] theorem coefficients_apply (σ : K →+* K) (x : ι →₀ K) (i : ι) :
    coefficients σ x i = σ (x i) := rfl

/-- A shortest nonzero relation, normalized at one coefficient, is fixed. -/
theorem exists_fixed_relation (σ : K →+* K) (W : Submodule K (ι →₀ K))
    (stable : ∀ x ∈ W, coefficients σ x ∈ W) (x : ι →₀ K)
    (hx : x ∈ W) (hne : x ≠ 0) :
    ∃ y : ι →₀ K, y ∈ W ∧ y ≠ 0 ∧ y.support ⊆ x.support ∧
      coefficients σ y = y := by
  obtain ⟨y, hy, hyne, hys, hyf⟩ :=
    StableIdealDescent.exists_fixed_relation_family (fun _ : Unit => σ) W
      (fun _ => stable) x hx hne
  exact ⟨y, hy, hyne, hys, hyf ()⟩

/-- Stable relations are spanned by fixed relations. The proof uses decreasing
finite supports, so arbitrary index sets and infinite-dimensional modules work. -/
theorem le_of_fixed_relations (σ : K →+* K) (W D : Submodule K (ι →₀ K))
    (stable : ∀ x ∈ W, coefficients σ x ∈ W)
    (fixed : ∀ y ∈ W, coefficients σ y = y → y ∈ D) : W ≤ D :=
  StableIdealDescent.le_of_fixed_relations_family (fun _ : Unit => σ) W D
    (fun _ => stable) (fun y hy hyf => fixed y hy (hyf ()))

section FiniteField
variable (k : Type*) [Field k] [Fintype k] [Algebra k K]

/-- The only q-power fixed coefficients in any field extension are base scalars. -/
theorem pow_card_fixed (a : K) (h : a ^ Fintype.card k = a) :
    ∃ c : k, algebraMap k K c = a := by
  classical
  let p : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
  have hc : p.roots.card = p.natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X (R := k) Fintype.one_lt_card]
    simp
  have hm := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (algebraMap k K).injective hc
  have ha : a ∈ (p.map (algebraMap k K)).roots := by
    rw [Polynomial.mem_roots]
    · simp [p, Polynomial.IsRoot.def, h]
    · simp only [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
      exact Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
  rw [← hm, Multiset.mem_map] at ha
  obtain ⟨c, _, hc⟩ := ha
  exact ⟨c, hc⟩

end FiniteField

section Tensor
open scoped TensorProduct
variable {k : Type*} [Field k] [Algebra k K]
variable {R : Type*} [CommRing R] [Algebra k R]

/-- Literal semilinear coefficient map, leaving the base algebra fixed. -/
def tensorCoefficients (σ : K ≃ₐ[k] K) : K ⊗[k] R ≃ₐ[k] K ⊗[k] R :=
  StableIdealDescent.tensorCoefficients σ

@[simp] theorem tensorCoefficients_tmul (σ : K ≃ₐ[k] K) (a : K) (r : R) :
    tensorCoefficients (R := R) σ (a ⊗ₜ[k] r) = σ a ⊗ₜ[k] r := rfl

/-- Basis coefficients really transform by the specified field automorphism. -/
theorem repr_tensorCoefficients (b : Module.Basis ι k R) (σ : K ≃ₐ[k] K)
    (z : K ⊗[k] R) :
    (b.baseChange K).repr (tensorCoefficients σ z) =
      coefficients σ.toRingEquiv.toRingHom ((b.baseChange K).repr z) :=
  StableIdealDescent.repr_tensorCoefficients b σ z

/-- A fixed relation comes from the literal right-hand base algebra. -/
theorem fixed_tensor_in_base (σ : K ≃ₐ[k] K)
    (fixedField : ∀ a : K, σ a = a → ∃ c : k, algebraMap k K c = a)
    (z : K ⊗[k] R) (hz : tensorCoefficients σ z = z) :
    ∃ r : R, (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R) r = z :=
  StableIdealDescent.fixed_tensor_in_base_family (fun _ : Unit => σ)
    (fun a ha => fixedField a (ha ())) z (fun _ => hz)

/-- Effective descent of a coefficient-stable ideal from its contraction.
The fixed-field condition is explicit here and derived in the finite-field application. -/
theorem ideal_map_comap (σ : K ≃ₐ[k] K)
    (fixedField : ∀ a : K, σ a = a → ∃ c : k, algebraMap k K c = a)
    (I : Ideal (K ⊗[k] R))
    (stable : ∀ z ∈ I, tensorCoefficients σ z ∈ I) :
    (I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom = I :=
  StableIdealDescent.ideal_map_comap_family (fun _ : Unit => σ)
    (fun a ha => fixedField a (ha ())) I (fun _ => stable)

/-- Finite-field Frobenius stability supplies all descent inputs internally. -/
theorem ideal_frobenius_descent [Fintype k] [Algebra.IsAlgebraic k K]
    (I : Ideal (K ⊗[k] R))
    (stable : ∀ z ∈ I, tensorCoefficients
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K) z ∈ I) :
    (I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom = I :=
  ideal_map_comap (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    (fun a ha => pow_card_fixed k a ha) I stable

local instance tensorQuotCommRing (I : Ideal (K ⊗[k] R)) : CommRing ((K ⊗[k] R) ⧸ I) :=
  Ideal.Quotient.commRing _

/-- Quotient coordinates descend by contraction, and retain the literal base map. -/
def quotientFromBase (I : Ideal (K ⊗[k] R)) :
    R ⧸ I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom
      →ₐ[k] (K ⊗[k] R) ⧸ I :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ k I).comp Algebra.TensorProduct.includeRight)
    (fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr hr)

/-- The natural tensor map from the contracted quotient to the extension quotient. -/
def quotientTensorMap (I : Ideal (K ⊗[k] R)) :
    K ⊗[k] (R ⧸ I.comap
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom)
      →ₐ[K] (K ⊗[k] R) ⧸ I :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (quotientFromBase I)
    (fun _ _ => Commute.all _ _)

@[simp] theorem quotientTensorMap_tmul (I : Ideal (K ⊗[k] R)) (a : K) (r : R) :
    quotientTensorMap I (a ⊗ₜ[k] Ideal.Quotient.mk (I.comap
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom) r) =
      Ideal.Quotient.mk I (a ⊗ₜ[k] r) := by
  change algebraMap K _ a * Ideal.Quotient.mk I (1 ⊗ₜ[k] r) = _
  rw [← (Ideal.Quotient.mkₐ K I).commutes a]
  change (Ideal.Quotient.mkₐ K I) (a ⊗ₜ[k] 1) *
    (Ideal.Quotient.mkₐ K I) (1 ⊗ₜ[k] r) =
      (Ideal.Quotient.mkₐ K I) (a ⊗ₜ[k] r)
  simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A descended ideal makes the natural quotient tensor map an isomorphism. -/
def quotientTensorEquiv (σ : K ≃ₐ[k] K)
    (fixedField : ∀ a : K, σ a = a → ∃ c : k, algebraMap k K c = a)
    (I : Ideal (K ⊗[k] R))
    (stable : ∀ z ∈ I, tensorCoefficients σ z ∈ I) :
    K ⊗[k] (R ⧸ I.comap
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom)
      ≃ₐ[K] (K ⊗[k] R) ⧸ I := by
  let J := I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom
  let raw : K ⊗[k] R →ₐ[K] K ⊗[k] (R ⧸ J) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k J)
  have hk : I ≤ RingHom.ker raw := by
    rw [← ideal_map_comap σ fixedField I stable, Ideal.map_le_iff_le_comap]
    intro r hr
    change raw (1 ⊗ₜ[k] r) = 0
    change (1 : K) ⊗ₜ[k] Ideal.Quotient.mk J r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero]
  let inv := Ideal.Quotient.liftₐ I raw (fun r hr => hk hr)
  refine AlgEquiv.ofAlgHom (quotientTensorMap I) inv ?_ ?_
  · apply AlgHom.ext
    intro c
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    change quotientTensorMap I (raw z) = Ideal.Quotient.mk I z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a r => exact quotientTensorMap_tmul I a r
    | add z w hz hw => simp only [map_add, hz, hw]

  · apply AlgHom.ext
    intro z
    change inv (quotientTensorMap I z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a c =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [quotientTensorMap_tmul]
      rfl
    | add z w hz hw => simp only [map_add, hz, hw]

@[simp] theorem quotientTensorEquiv_tmul (σ : K ≃ₐ[k] K)
    (fixedField : ∀ a : K, σ a = a → ∃ c : k, algebraMap k K c = a)
    (I : Ideal (K ⊗[k] R)) (stable : ∀ z ∈ I, tensorCoefficients σ z ∈ I)
    (a : K) (r : R) :
    quotientTensorEquiv σ fixedField I stable (a ⊗ₜ[k]
      Ideal.Quotient.mk (I.comap
        (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom) r) =
      Ideal.Quotient.mk I (a ⊗ₜ[k] r) :=
  quotientTensorMap_tmul I a r

section Iterated
variable {A : Type*} [CommRing A] [Algebra A k] [Algebra A K]
  [IsScalarTower A k K]
variable (S : Type*) [CommRing S] [Algebra A S]

/-- Associativity is compatible with twisting the extension coefficient. -/
theorem cancelBaseChange_twist (σ : K ≃ₐ[k] K) (z : K ⊗[k] (k ⊗[A] S)) :
    Algebra.TensorProduct.cancelBaseChange A k K K S (tensorCoefficients σ z) =
      Algebra.TensorProduct.congr (σ.restrictScalars A) (AlgEquiv.refl : S ≃ₐ[A] S)
        (Algebra.TensorProduct.cancelBaseChange A k K K S z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a r =>
    induction r using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul b r =>
      change (b • σ a) ⊗ₜ[A] r = σ (b • a) ⊗ₜ[A] r
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes]
    | add r s hr hs => simp only [TensorProduct.tmul_add, map_add, hr, hs]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The iterated comparison includes the base fiber by its coefficient map. -/
theorem cancelBaseChange_includeRight :
    (Algebra.TensorProduct.cancelBaseChange A k K K S).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight : k ⊗[A] S →ₐ[k]
        K ⊗[k] (k ⊗[A] S)).toRingHom =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A k K)
        (AlgHom.id A S)).toRingHom := by
  apply RingHom.ext
  intro z
  change Algebra.TensorProduct.cancelBaseChange A k K K S (1 ⊗ₜ[k] z) =
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A k K) (AlgHom.id A S) z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul b r =>
    change (b • (1 : K)) ⊗ₜ[A] r = algebraMap k K b ⊗ₜ[A] r
    rw [Algebra.smul_def, mul_one]
  | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]

end Iterated

end Tensor

end LocalDensityMass.FrobeniusDescent
