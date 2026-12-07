import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry
import LocalDensityMass.Invariants.VertexParity

/-! H integral reflections from unit normalized norms. The special-fiber
model map and unramified base-change comparison are separate obligations. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ)

/-- One-sided pairing divided by π^i, defined on the whole lattice. -/
def reflectionPairingValue (v : L.normLattice π i) (x : Fin n → A) : A :=
  Classical.choose (v.property.1 x)

omit [CharZero A] in
theorem reflectionPairingValue_spec (v : L.normLattice π i) (x : Fin n → A) :
    π^i * L.reflectionPairingValue π i v x = L.h v x :=
  (Classical.choose_spec (v.property.1 x)).symm

def reflectionPairing (hπ : π ≠ 0) (v : L.normLattice π i) :
    (Fin n → A) →ₗ[A] A where
  toFun := L.reflectionPairingValue π i v
  map_add' x y := by
    apply mul_left_cancel₀ (pow_ne_zero i hπ)
    rw [mul_add,L.reflectionPairingValue_spec,L.reflectionPairingValue_spec,
      L.reflectionPairingValue_spec]
    simp
  map_smul' a x := by
    apply mul_left_cancel₀ (pow_ne_zero i hπ)
    change π^i * L.reflectionPairingValue π i v (a • x) =
      π^i * (a * L.reflectionPairingValue π i v x)
    rw [mul_left_comm,L.reflectionPairingValue_spec,L.reflectionPairingValue_spec]
    simp

variable (hπ : π ≠ 0) (v : L.normLattice π i)
    (hv : IsUnit (L.integralQValue π i v))

/-- Integral coefficient h(v,x)/(π^i q_i(v)); the denominator q_i(v) is a unit. -/
def reflectionCoefficient : (Fin n → A) →ₗ[A] A :=
  (↑(hv.unit⁻¹) : A) • L.reflectionPairing π i hπ v

omit [CharZero A] in
theorem reflectionCoefficient_spec (x : Fin n → A) :
    π^i * L.integralQValue π i v * L.reflectionCoefficient π i hπ v hv x =
      L.h v x := by
  change π^i * L.integralQValue π i v *
    ((↑(hv.unit⁻¹) : A) * L.reflectionPairingValue π i v x) = _
  have hu : L.integralQValue π i v * (↑(hv.unit⁻¹) : A) = 1 := by
    simpa only [hv.unit_spec] using hv.unit.mul_inv
  calc
    _ = π^i * (L.integralQValue π i v * (↑(hv.unit⁻¹) : A)) *
        L.reflectionPairingValue π i v x := by ring
    _ = L.h v x := by rw [hu,mul_one,L.reflectionPairingValue_spec]

theorem reflectionCoefficient_self : L.reflectionCoefficient π i hπ v hv v = 2 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hπ) hv.ne_zero)
  rw [L.reflectionCoefficient_spec]
  change L.Q v = π^i * L.integralQValue π i v * 2
  rw [← L.integralQValue_spec π i v]
  ring

/-- The reflection x ↦ x-c(x)v as an integral linear endomorphism. -/
def reflectionLinear : (Fin n → A) →ₗ[A] (Fin n → A) :=
  LinearMap.id - (L.reflectionCoefficient π i hπ v hv).smulRight (v : Fin n → A)

omit [CharZero A] in
@[simp] theorem reflectionLinear_apply (x : Fin n → A) :
    L.reflectionLinear π i hπ v hv x = x -
      L.reflectionCoefficient π i hπ v hv x • (v : Fin n → A) := rfl

theorem reflectionLinear_involutive :
    Function.Involutive (L.reflectionLinear π i hπ v hv) := by
  intro x
  simp only [reflectionLinear_apply,map_sub,map_smul,
    L.reflectionCoefficient_self]
  module

omit [CharZero A] in
theorem reflectionLinear_pairing (x y : Fin n → A) :
    L.h (L.reflectionLinear π i hπ v hv x) (L.reflectionLinear π i hπ v hv y) =
      L.h x y := by
  have hx := L.reflectionCoefficient_spec π i hπ v hv x
  have hy := L.reflectionCoefficient_spec π i hπ v hv y
  have hvv := L.integralQValue_spec π i v
  change (2*π^i)*L.integralQValue π i v = L.h v v at hvv
  rw [reflectionLinear_apply,reflectionLinear_apply]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [L.h_symmetric.eq x v,← hx,← hy,← hvv]
  ring

/-- Integral Q-isometry constructed solely from v∈B_i and unit q_i(v). -/
def integralReflection : L.IntegralIsometry L where
  toLinearEquiv :=
    { toLinearMap := L.reflectionLinear π i hπ v hv
      invFun := L.reflectionLinear π i hπ v hv
      left_inv := L.reflectionLinear_involutive π i hπ v hv
      right_inv := L.reflectionLinear_involutive π i hπ v hv }
  map_app' x := L.reflectionLinear_pairing π i hπ v hv x x

@[simp] theorem integralReflection_apply (x : Fin n → A) :
    L.integralReflection π i hπ v hv x = x -
      L.reflectionCoefficient π i hπ v hv x • (v : Fin n → A) := rfl

omit [CharZero A] in
/-- Coefficients at higher levels gain the exact required power of π. -/
theorem reflectionCoefficient_dvd (j : ℕ) (x : L.normLattice π j) :
    π^(j-i) ∣ L.reflectionCoefficient π i hπ v hv x := by
  by_cases hij : j ≤ i
  · simp [Nat.sub_eq_zero_of_le hij]
  · have hij' : i ≤ j := by omega
    obtain ⟨t,ht⟩ := x.property.1 v
    rw [L.h_symmetric.eq x v] at ht
    have he := L.reflectionCoefficient_spec π i hπ v hv x
    have hj : j = i+(j-i) := by omega
    rw [ht] at he
    have hp : π^j = π^i * π^(j-i) := by rw [← pow_add]; congr 1
    rw [hp] at he
    have he' : π^i * (L.integralQValue π i v *
        L.reflectionCoefficient π i hπ v hv x) = π^i * (π^(j-i)*t) := by
      simpa only [mul_assoc] using he
    have hc := mul_left_cancel₀ (pow_ne_zero i hπ) he'
    have hu : (↑(hv.unit⁻¹) : A) * L.integralQValue π i v = 1 := by
      simpa only [hv.unit_spec] using hv.unit.inv_mul
    refine ⟨(↑(hv.unit⁻¹) : A)*t,?_⟩
    calc
      _ = ((↑(hv.unit⁻¹) : A)*L.integralQValue π i v) *
          L.reflectionCoefficient π i hπ v hv x := by rw [hu,one_mul]
      _ = π^(j-i)*((↑(hv.unit⁻¹) : A)*t) := by rw [mul_assoc,hc]; ring

omit [CharZero A] in
/-- Unnormalized reflection equation. No division by two in A. -/
theorem mul_reflectionCoefficient_eq (x : Fin n → A) :
    L.Q v * L.reflectionCoefficient π i hπ v hv x = 2*L.h x v := by
  rw [← L.integralQValue_spec π i v,L.h_symmetric.eq x v,
    ← L.reflectionCoefficient_spec π i hπ v hv x]
  ring

/-- The integral coefficient equals the manuscript's field quotient. -/
theorem reflectionCoefficient_fraction (x : Fin n → A) :
    algebraMap A F (L.reflectionCoefficient π i hπ v hv x) =
      2*algebraMap A F (L.h x v) / algebraMap A F (L.Q v) := by
  have hq : L.Q v ≠ 0 := by
    rw [← L.integralQValue_spec π i v]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
      (pow_ne_zero i hπ)) hv.ne_zero
  have hqF : algebraMap A F (L.Q v) ≠ 0 :=
    fun h => hq ((IsFractionRing.injective A F) (by simpa using h))
  apply (eq_div_iff hqF).mpr
  have hc := congrArg (algebraMap A F) (L.mul_reflectionCoefficient_eq π i hπ v hv x)
  simpa only [map_mul,map_ofNat,mul_comm] using hc

@[simp] theorem integralReflection_self :
    L.integralReflection π i hπ v hv v = -(v : Fin n → A) := by
  rw [integralReflection_apply,L.reflectionCoefficient_self]
  module

include hπ in
/-- Form normalization agrees when the vector and index are scaled together. -/
theorem integralQValue_rescale (w : L.normLattice π (i+2))
    (hw : (w : Fin n → A) = π • (v : Fin n → A)) :
    L.integralQValue π (i+2) w = L.integralQValue π i v := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
    (pow_ne_zero (i+2) hπ))
  rw [L.integralQValue_spec,hw,QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  rw [← L.integralQValue_spec π i v,pow_add,pow_two]
  ring

/-- Integral reflections are unchanged by multiplying the vector by π.
Both B-memberships are actual, not a supplied reflection comparison. -/
theorem integralReflection_rescale (w : L.normLattice π (i+2))
    (hw : (w : Fin n → A) = π • (v : Fin n → A))
    (hwunit : IsUnit (L.integralQValue π (i+2) w)) :
    L.integralReflection π (i+2) hπ w hwunit = L.integralReflection π i hπ v hv := by
  have hq0 : L.Q v ≠ 0 := by
    rw [← L.integralQValue_spec π i v]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0) (pow_ne_zero i hπ)) hv.ne_zero
  apply DFunLike.ext
  intro x
  have hnew := L.mul_reflectionCoefficient_eq π (i+2) hπ w hwunit x
  have hold := L.mul_reflectionCoefficient_eq π i hπ v hv x
  rw [hw,QuadraticMap.map_smul] at hnew
  simp only [map_smul,smul_eq_mul] at hnew
  have hc : π * L.reflectionCoefficient π (i+2) hπ w hwunit x =
      L.reflectionCoefficient π i hπ v hv x := by
    apply mul_left_cancel₀ hq0
    apply mul_left_cancel₀ hπ
    calc
      _ = π*π*L.Q v*L.reflectionCoefficient π (i+2) hπ w hwunit x := by ring
      _ = 2*(π*L.h x v) := hnew
      _ = π*(L.Q v*L.reflectionCoefficient π i hπ v hv x) := by rw [hold]; ring
  rw [integralReflection_apply,integralReflection_apply,hw,smul_smul]
  rw [mul_comm _ π,hc]

variable {κ : Type*} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- Exact Q test for zero reduced quadratic value. -/
theorem residualQuadratic_mk_eq_zero_iff_deep_norm (j : ℕ)
    (x : L.normLattice D.uniformizer j) :
    letI := L.residualModule D j;
    L.residualQuadratic D j (Submodule.Quotient.mk x) = 0 ↔
      (2*D.uniformizer^(j+1)) ∣ L.Q x := by
  letI := L.residualModule D j
  rw [L.residualQuadratic_mk]
  have hk : D.reduction (L.integralQValue D.uniformizer j x) = 0 ↔
      D.uniformizer ∣ L.integralQValue D.uniformizer j x := by
    change L.integralQValue D.uniformizer j x ∈ RingHom.ker D.reduction ↔ _
    rw [D.reduction_kernel,Ideal.mem_span_singleton]
  rw [hk,← L.integralQValue_spec D.uniformizer j x,pow_succ]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    rw [ht]; ring
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
      (pow_ne_zero j D.uniformizer_irreducible.ne_zero))
    calc
      _ = 2*(D.uniformizer^j*D.uniformizer)*t := ht
      _ = (2*D.uniformizer^j)*(D.uniformizer*t) := by ring

omit [IsDiscreteValuationRing A] in
/-- On B_i the divided pairing is the already checked integral quadratic polar. -/
theorem reflectionPairingValue_eq_polar (x : L.normLattice π i) :
    L.reflectionPairingValue π i v x =
      (L.integralQuadratic π i hπ).polarBilin x v := by
  apply mul_left_cancel₀ (pow_ne_zero i hπ)
  rw [L.reflectionPairingValue_spec,L.integralQuadratic_polar_spec,L.h_symmetric.eq v x]

/-- Literal own-level residual action, with its integral coefficient reduced. -/
theorem integralReflection_residual_mk (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v))
    (x : L.normLattice D.uniformizer i) :
    letI := L.residualModule D i;
    (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D i
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk x -
        D.reduction (L.reflectionCoefficient D.uniformizer i
          D.uniformizer_irreducible.ne_zero v hv x) • Submodule.Quotient.mk v := by
  letI := L.residualModule D i
  rw [IntegralIsometry.residualEquiv_mk]
  have hs (a : A) (z : L.Residual D i) : D.reduction a • z = a • z :=
    ResidueScalars.module_map_smul D.reduction D.reduction_surjective _ a z
  rw [hs,← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_sub]
  congr 1

/-- The source characteristic-two symmetry on the own-level quadratic quotient. -/
theorem integralReflection_residual_own (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v)) (z : L.Residual D i) :
    letI := L.residualModule D i;
    (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D i z =
      z + (QuadraticMap.polar (L.residualQuadratic D i) z (Submodule.Quotient.mk v) /
        L.residualQuadratic D i (Submodule.Quotient.mk v)) • Submodule.Quotient.mk v := by
  letI := L.residualModule D i
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
  rw [L.integralReflection_residual_mk]
  have hc : L.integralQValue D.uniformizer i v *
      L.reflectionCoefficient D.uniformizer i D.uniformizer_irreducible.ne_zero v hv x =
      (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero).polarBilin x v := by
    apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
    rw [← mul_assoc,L.reflectionCoefficient_spec,L.integralQuadratic_polar_spec,
      L.h_symmetric.eq v x]
  have hr := congrArg D.reduction hc
  rw [map_mul] at hr
  have hq := (hv.map D.reduction).ne_zero
  have hcoef : D.reduction (L.reflectionCoefficient D.uniformizer i
      D.uniformizer_irreducible.ne_zero v hv x) =
      QuadraticMap.polar (L.residualQuadratic D i)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk v) /
        L.residualQuadratic D i (Submodule.Quotient.mk v) := by
    rw [L.residualQuadratic_polar_mk,L.residualQuadratic_mk]
    apply (eq_div_iff hq).mpr
    simpa only [mul_comm] using hr
  have hn (w : L.Residual D i) : -w = w := by
    rw [← neg_one_smul κ w,CharTwo.neg_eq,one_smul]
  rw [hcoef,sub_eq_add_neg,hn]

/-- At every other level, the reflection displacement has zero quadratic value
and zero polar pairing: membership is in the quadratic kernel, not only X_j. -/
theorem integralReflection_displacement_kernel (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v)) (j : ℕ) (hji : j ≠ i)
    (x : L.normLattice D.uniformizer j) :
    let e := L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv;
    x - e.normEquiv D.uniformizer j x ∈ L.quadraticKernel D j := by
  let e := L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv
  let c := L.reflectionCoefficient D.uniformizer i D.uniformizer_irreducible.ne_zero v hv x
  let z := x - e.normEquiv D.uniformizer j x
  have hz : (z : Fin n → A) = c • (v : Fin n → A) := by
    change (x : Fin n → A) - ((x : Fin n → A) - c • (v : Fin n → A)) = _
    module
  obtain ⟨t,ht⟩ := L.reflectionCoefficient_dvd D.uniformizer i
    D.uniformizer_irreducible.ne_zero v hv j x
  change c = D.uniformizer^(j-i)*t at ht
  have hdeep : (2*D.uniformizer^(j+1)) ∣ L.Q z := by
    have hd : D.uniformizer^(j+1) ∣
        D.uniformizer^i * D.uniformizer^(j-i) * D.uniformizer^(j-i) := by
      rw [← pow_add,← pow_add]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨b,hb⟩ := hd
    refine ⟨b*t*t*L.integralQValue D.uniformizer i v,?_⟩
    rw [hz,QuadraticMap.map_smul]
    simp only [smul_eq_mul]
    rw [← L.integralQValue_spec D.uniformizer i v,ht]
    calc
      _ = 2*(D.uniformizer^i * D.uniformizer^(j-i) * D.uniformizer^(j-i))*
          (t*t*L.integralQValue D.uniformizer i v) := by ring
      _ = _ := by rw [hb]; ring
  have hpol (y : L.normLattice D.uniformizer j) : D.uniformizer^(j+1) ∣ L.h z y := by
    rw [hz,map_smul]
    change D.uniformizer^(j+1) ∣ c*L.h v y
    by_cases hij : j < i
    · exact (pow_dvd_pow D.uniformizer (by omega)).trans
        (dvd_mul_of_dvd_right (v.property.1 y) c)
    · have hij' : i < j := by omega
      have hc : D.uniformizer ∣ c := by
        simpa only [pow_one] using
          (pow_dvd_pow D.uniformizer (show 1 ≤ j-i by omega)).trans (show D.uniformizer^(j-i) ∣ c from ⟨t,ht⟩)
      obtain ⟨a,ha⟩ := hc
      obtain ⟨b,hb⟩ := y.property.1 v
      rw [L.h_symmetric.eq y v] at hb
      refine ⟨a*b,?_⟩
      rw [ha,hb,pow_succ]; ring
  change z ∈ L.quadraticKernel D j
  refine ⟨?_,?_⟩
  · exact (L.residualQuadratic_mk_eq_zero_iff_deep_norm D j z).mpr hdeep
  · intro y
    exact (L.residualQuadratic_polar_mk_eq_zero_iff D j z y).mpr (hpol y)

/-- The arithmetic off-level part of lem5a on the canonical carriers. -/
theorem integralReflection_residual_other (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v)) (j : ℕ) (hji : j ≠ i)
    (z : L.Residual D j) :
    (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D j z = z := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D j) z
  rw [IntegralIsometry.residualEquiv_mk]
  apply Eq.symm
  exact (Submodule.Quotient.eq _).mpr
    (L.integralReflection_displacement_kernel (D := D) i v hv j hji x)

/-- Odd reflection vectors act trivially on every residual quotient. -/
theorem integralReflection_residual_trivial (v : L.normLattice D.uniformizer i)
    (hv : IsUnit (L.integralQValue D.uniformizer i v))
    (hp : ∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h v y)
    (j : ℕ) (z : L.Residual D j) :
    (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D j z = z := by
  by_cases hji : j = i
  · subst j
    letI := L.residualModule D i
    rw [L.integralReflection_residual_own]
    have hz : QuadraticMap.polar (L.residualQuadratic D i) z (Submodule.Quotient.mk v) = 0 := by
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
      apply (L.residualQuadratic_polar_mk_eq_zero_iff D i x v).mpr
      rw [L.h_symmetric.eq x v]
      exact hp x
    rw [hz,zero_div,zero_smul,add_zero]
  · exact L.integralReflection_residual_other (D := D) i v hv j hji z

/-- Source odd reflection vectors, derived from dimension parity. The
kernel here is that of the product of residual actions; π₀(U) remains separate. -/
theorem exists_oddIntegralReflection (hi : Odd (L.residualDimension D i)) :
    ∃ v : L.normLattice D.uniformizer i,
      ∃ hv : IsUnit (L.integralQValue D.uniformizer i v),
        (∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h v y) ∧
        ∀ j (z : L.Residual D j),
          (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D j z = z := by
  obtain ⟨v,hq,hp⟩ := (L.residualDimension_odd_iff_witness D i).mp hi
  have hu : IsUnit (L.integralQValue D.uniformizer i v) := by
    rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
      ← D.reduction_kernel]
    change D.reduction (L.integralQValue D.uniformizer i v) ≠ 0
    exact (L.residualQuadratic_mk_ne_zero_iff D i v).mpr hq
  exact ⟨v,hu,hp,fun j z => L.integralReflection_residual_trivial (D := D) i v hu hp j z⟩

/-- The finite I_odd supplies an odd reflection at each index. -/
theorem exists_oddIndexIntegralReflection (hi : i ∈ L.oddResidualIndices D) :
    ∃ v : L.normLattice D.uniformizer i,
      ∃ hv : IsUnit (L.integralQValue D.uniformizer i v),
        (∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h v y) ∧
        ∀ j (z : L.Residual D j),
          (L.integralReflection D.uniformizer i D.uniformizer_irreducible.ne_zero v hv).residualEquiv D j z = z :=
  L.exists_oddIntegralReflection (D := D) i ((L.mem_oddResidualIndices D i).mp hi).2

end LocalDensityMass.BasedLattice
