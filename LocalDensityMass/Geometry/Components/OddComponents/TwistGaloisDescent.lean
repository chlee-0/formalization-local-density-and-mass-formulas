import LocalDensityMass.Geometry.Components.OddComponents.TwistRingDescent

/-! Quadratic Galois descent along the root algebra of `lem:auxiliary-plane-twist`.

B = TwistRing τ = A[X]/(X^2+X-τ) with the same θ and
σ = twistSigma of `AuxiliaryPlaneTwist`.
* δ = θ - σ(θ) = 2θ + 1 satisfies δ² = 1 + 4τ, and δ is the value at θ of the derivative of
  X^2+X-τ. At a dyadic base 2 lies in the maximal ideal, so 1 + 4τ and δ are units.
  B is free and finite over A, hence faithfully flat.
* For a commutative B-algebra C and an A-algebra involution ι of C that is σ-semilinear
  (ι(b) = σ(b) on the image of B), y = δ⁻¹(c - ι c) and x = c - θy are ι-fixed with
  c = x + θy, and these fixed coordinates are unique. No division by 2 is used.
* The canonical A-algebra map C^ι ⊗_A B → C, s ⊗ b ↦ s·b, is an isomorphism. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Polynomial TensorProduct
universe u v

variable {A F : Type u} {κ : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]

/-- 2 lies in the maximal ideal of the dyadic base. -/
theorem dyadic_two_mem_maximalIdeal (D : DyadicBase A κ) :
    (2 : A) ∈ IsLocalRing.maximalIdeal A := by
  have hπ : D.uniformizer ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.mem_maximalIdeal _).mpr
      (mem_nonunits_iff.mpr D.uniformizer_irreducible.not_isUnit)
  rw [D.two_eq]
  exact (IsLocalRing.maximalIdeal A).mul_mem_left _
    ((IsLocalRing.maximalIdeal A).pow_mem_of_mem hπ _ D.ramification_pos)

/-- 1 + 4τ is a unit at a dyadic base. -/
theorem dyadic_isUnit_one_add_four_mul (D : DyadicBase A κ) (τ : A) : IsUnit (1 + 4 * τ) := by
  by_contra h
  have hm : 1 + 4 * τ ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)
  have h4 : 4 * τ ∈ IsLocalRing.maximalIdeal A := by
    have he : (4 : A) * τ = 2 * τ * 2 := by ring
    rw [he]
    exact (IsLocalRing.maximalIdeal A).mul_mem_left _ (dyadic_two_mem_maximalIdeal D)
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    simpa using (IsLocalRing.maximalIdeal A).sub_mem hm h4
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

section Ring
variable (τ : A)

/-- δ = 2θ + 1, the difference of the two roots. -/
def twistDelta : TwistRing τ := 2 * theta τ + 1

theorem theta_sub_sigma_theta : theta τ - twistSigma τ (theta τ) = twistDelta τ := by
  rw [sigma_theta, twistDelta]
  ring

theorem twistSigma_twistDelta : twistSigma τ (twistDelta τ) = -twistDelta τ := by
  simp only [twistDelta, map_add, map_mul, map_one, map_ofNat, sigma_theta]
  ring

/-- δ² = 1 + 4τ in the same ring. -/
theorem twistDelta_mul_self :
    twistDelta τ * twistDelta τ = algebraMap A (TwistRing τ) (1 + 4 * τ) := by
  rw [twistDelta, map_add, map_one, map_mul, map_ofNat]
  linear_combination 4 * theta_relation τ

/-- δ is the derivative of X^2+X-τ evaluated at θ. -/
theorem twistDelta_eq_aeval_derivative :
    aeval (theta τ) (derivative (twistPolynomial τ)) = twistDelta τ := by
  simp [twistPolynomial, twistDelta, derivative_X_pow] <;> ring

/-- At a dyadic base δ is a unit. -/
theorem isUnit_twistDelta (D : DyadicBase A κ) : IsUnit (twistDelta τ) := by
  apply isUnit_of_mul_isUnit_left (y := twistDelta τ)
  rw [twistDelta_mul_self]
  exact (dyadic_isUnit_one_add_four_mul D τ).map (algebraMap A (TwistRing τ))

/-- The same cover is a free finite A-module. -/
theorem twistRing_free : Module.Free A (TwistRing τ) :=
  (twistPolynomial_monic τ).free_adjoinRoot

theorem twistRing_finite : Module.Finite A (TwistRing τ) :=
  (twistPolynomial_monic τ).finite_adjoinRoot

/-- The same cover is faithfully flat over A. -/
theorem twistRing_faithfullyFlat : Module.FaithfullyFlat A (TwistRing τ) := by
  haveI : Nontrivial (TwistRing τ) := (twistRing_algebraMap_injective τ).nontrivial
  haveI := twistRing_free τ
  infer_instance

end Ring

section Descent
variable (τ : A) (hδ : IsUnit (twistDelta τ))
variable {C : Type*} [CommRing C] [Algebra (TwistRing τ) C] [Algebra A C]
  [IsScalarTower A (TwistRing τ) C]
variable (ι : C →ₐ[A] C)
  (hsemi : ∀ b : TwistRing τ, ι (algebraMap (TwistRing τ) C b) =
    algebraMap (TwistRing τ) C (twistSigma τ b))
  (hinv : ∀ c, ι (ι c) = c)

/-- The ι-fixed A-subalgebra C^ι. -/
def twistFixed : Subalgebra A C := AlgHom.equalizer ι (AlgHom.id A C)

theorem mem_twistFixed (c : C) : c ∈ twistFixed ι ↔ ι c = c :=
  AlgHom.mem_equalizer ι (AlgHom.id A C) c

/-- σ(δ⁻¹) = -δ⁻¹. -/
theorem twistSigma_deltaInv :
    twistSigma τ (↑hδ.unit⁻¹ : TwistRing τ) = -(↑hδ.unit⁻¹ : TwistRing τ) := by
  have h2 : twistDelta τ * (↑hδ.unit⁻¹ : TwistRing τ) = 1 := hδ.mul_val_inv
  have h1 : twistSigma τ (↑hδ.unit⁻¹ : TwistRing τ) * (-twistDelta τ) = 1 := by
    rw [← twistSigma_twistDelta, ← map_mul, mul_comm, h2, map_one]
  linear_combination (-twistSigma τ (↑hδ.unit⁻¹ : TwistRing τ)) * h2 -
    (↑hδ.unit⁻¹ : TwistRing τ) * h1

/-- The θ-coordinate y = δ⁻¹(c - ι c). -/
def twistDescentY (c : C) : C :=
  algebraMap (TwistRing τ) C (↑hδ.unit⁻¹) * (c - ι c)

/-- The constant coordinate x = c - θy. -/
def twistDescentX (c : C) : C :=
  c - algebraMap (TwistRing τ) C (theta τ) * twistDescentY τ hδ ι c

include hsemi hinv in
theorem twistDescentY_fixed (c : C) : ι (twistDescentY τ hδ ι c) = twistDescentY τ hδ ι c := by
  rw [twistDescentY, map_mul, hsemi, map_sub, hinv, twistSigma_deltaInv, map_neg]
  ring

include hsemi hinv in
theorem twistDescentX_fixed (c : C) : ι (twistDescentX τ hδ ι c) = twistDescentX τ hδ ι c := by
  have hy := twistDescentY_fixed τ hδ ι hsemi hinv c
  have hδ1 : algebraMap (TwistRing τ) C (twistDelta τ) *
      algebraMap (TwistRing τ) C (↑hδ.unit⁻¹) = 1 := by
    rw [← map_mul, hδ.mul_val_inv, map_one]
  have hσθ : twistSigma τ (theta τ) = theta τ - twistDelta τ := by
    rw [← theta_sub_sigma_theta]
    ring
  rw [twistDescentX, map_sub, map_mul, hsemi, hy, hσθ, map_sub]
  unfold twistDescentY
  linear_combination (c - ι c) * hδ1

theorem twistDescent_decomp (c : C) :
    twistDescentX τ hδ ι c + algebraMap (TwistRing τ) C (theta τ) * twistDescentY τ hδ ι c = c := by
  rw [twistDescentX]
  ring

include hδ hsemi in
/-- The ι-fixed coordinates x + θy are unique. -/
theorem twistDescent_coords_unique {x y x' y' : C} (hx : ι x = x) (hy : ι y = y)
    (hx' : ι x' = x') (hy' : ι y' = y')
    (h : x + algebraMap (TwistRing τ) C (theta τ) * y =
      x' + algebraMap (TwistRing τ) C (theta τ) * y') : x = x' ∧ y = y' := by
  have hδ1 : algebraMap (TwistRing τ) C (twistDelta τ) *
      algebraMap (TwistRing τ) C (↑hδ.unit⁻¹) = 1 := by
    rw [← map_mul, hδ.mul_val_inv, map_one]
  have hσθ : twistSigma τ (theta τ) = theta τ - twistDelta τ := by
    rw [← theta_sub_sigma_theta]
    ring
  have h' := congrArg ι h
  rw [map_add, map_mul, map_add, map_mul, hsemi, hx, hy, hx', hy', hσθ, map_sub] at h'
  have hyy : y = y' := by
    linear_combination (algebraMap (TwistRing τ) C (↑hδ.unit⁻¹)) * h -
      (algebraMap (TwistRing τ) C (↑hδ.unit⁻¹)) * h' + (y' - y) * hδ1
  subst hyy
  exact ⟨by linear_combination h, rfl⟩

/-- The canonical A-algebra map C^ι ⊗_A B → C, s ⊗ b ↦ s·b. -/
def twistDescentMap : twistFixed ι ⊗[A] TwistRing τ →ₐ[A] C :=
  Algebra.TensorProduct.lift (twistFixed ι).val (IsScalarTower.toAlgHom A (TwistRing τ) C)
    (fun _ _ => Commute.all _ _)

theorem twistDescentMap_tmul (s : twistFixed ι) (b : TwistRing τ) :
    twistDescentMap τ ι (s ⊗ₜ b) = (s : C) * algebraMap (TwistRing τ) C b :=
  Algebra.TensorProduct.lift_tmul _ _ _ s b

/-- Every element of C^ι ⊗_A B is s ⊗ 1 + s' ⊗ θ. -/
theorem twistFixedTensor_exists (z : twistFixed ι ⊗[A] TwistRing τ) :
    ∃ s s' : twistFixed ι, s ⊗ₜ (1 : TwistRing τ) + s' ⊗ₜ theta τ = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul s b =>
    obtain ⟨c, d, rfl⟩ := twistRing_exists_coords τ b
    refine ⟨c • s, d • s, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, mul_one]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨s₁, s₁', rfl⟩ := h₁
    obtain ⟨s₂, s₂', rfl⟩ := h₂
    exact ⟨s₁ + s₂, s₁' + s₂', by rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel⟩

include hδ hsemi hinv in
/-- The canonical map C^ι ⊗_A B → C is bijective. -/
theorem twistDescentMap_bijective : Function.Bijective (twistDescentMap τ ι) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨s, s', rfl⟩ := twistFixedTensor_exists τ ι z
    rw [map_add, twistDescentMap_tmul, twistDescentMap_tmul, map_one, mul_one, mul_comm] at hz
    have hs := (mem_twistFixed ι (s : C)).mp s.2
    have hs' := (mem_twistFixed ι (s' : C)).mp s'.2
    obtain ⟨h1, h2⟩ := twistDescent_coords_unique τ hδ ι hsemi hs hs' (map_zero ι) (map_zero ι)
      (x' := 0) (y' := 0) (by rw [hz, mul_zero, add_zero])
    have e1 : s = 0 := Subtype.ext h1
    have e2 : s' = 0 := Subtype.ext h2
    rw [e1, e2, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  · intro c
    let x : twistFixed ι := ⟨twistDescentX τ hδ ι c,
      (mem_twistFixed ι _).mpr (twistDescentX_fixed τ hδ ι hsemi hinv c)⟩
    let y : twistFixed ι := ⟨twistDescentY τ hδ ι c,
      (mem_twistFixed ι _).mpr (twistDescentY_fixed τ hδ ι hsemi hinv c)⟩
    refine ⟨x ⊗ₜ (1 : TwistRing τ) + y ⊗ₜ theta τ, ?_⟩
    rw [map_add, twistDescentMap_tmul, twistDescentMap_tmul, map_one, mul_one, mul_comm]
    exact twistDescent_decomp τ hδ ι c

/-- The canonical isomorphism C^ι ⊗_A B ≅ C of the same root-ring descent. -/
def twistDescentEquiv : twistFixed ι ⊗[A] TwistRing τ ≃ₐ[A] C :=
  AlgEquiv.ofBijective (twistDescentMap τ ι) (twistDescentMap_bijective τ hδ ι hsemi hinv)

theorem twistDescentEquiv_tmul (s : twistFixed ι) (b : TwistRing τ) :
    twistDescentEquiv τ hδ ι hsemi hinv (s ⊗ₜ b) = (s : C) * algebraMap (TwistRing τ) C b :=
  twistDescentMap_tmul τ ι s b

end Descent

end LocalDensityMass.BasedLattice
