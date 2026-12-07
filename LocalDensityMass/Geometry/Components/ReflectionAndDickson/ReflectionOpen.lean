import LocalDensityMass.Geometry.Components.ReflectionAndDickson.TensorReflection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic

/-! Rank and affine coordinates of the reflection principal open.
The normalized quadratic polynomial is formed over A, before any scalar extension. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

omit [CharZero A] in
/-- A nonzero scalar multiple of the entire lattice lies in B_i. -/
theorem two_scale_smul_mem_normLattice (x : Fin n → A) :
    (2 * π^i) • x ∈ L.normLattice π i := by
  refine ⟨?_, ?_⟩
  · intro y
    simp only [LinearMap.map_smul₂, smul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left (π^i) 2) (L.h x y)
  · simp only [QuadraticMap.map_smul, smul_eq_mul]
    simpa [pow_two] using dvd_mul_of_dvd_left
      (dvd_pow_self (2 * π^i) (by decide : 2 ≠ 0)) (L.Q x)

variable [IsDiscreteValuationRing A]
include hπ in
/-- B_i has the rank. No saturation or flatness of later algebras is asserted. -/
theorem normLattice_finrank : Module.finrank A (L.normLattice π i) = n := by
  let f : (Fin n → A) →ₗ[A] L.normLattice π i :=
    ((2 * π^i) • LinearMap.id).codRestrict _ (L.two_scale_smul_mem_normLattice π i)
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg Subtype.val h
    change (2 * π^i) • x = (2 * π^i) • y at he
    exact smul_right_injective _ (mul_ne_zero (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
      (pow_ne_zero i hπ)) he
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  have hu := (L.normLattice π i).finrank_le
  simpa using Nat.le_antisymm hu hl

/-- A basis derived from the full-rank norm lattice. -/
def reflectionBasis : Module.Basis (Fin n) A (L.normLattice π i) :=
  Module.finBasisOfFinrankEq A _ (L.normLattice_finrank π i hπ)

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.ScalarExtension
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Free A M] {n : ℕ} (b : Module.Basis (Fin n) A M)
variable {T : Type*} [CommRing T] [Algebra A T]

/-- The tensor vector with the specified affine coordinates. -/
def coordinateVector (x : Fin n → T) : T ⊗[A] M := (b.baseChange T).equivFun.symm x

omit [Module.Free A M] in
theorem coordinateVector_eq_sum (x : Fin n → T) :
    coordinateVector b x = ∑ j, x j • (1 ⊗ₜ[A] b j) := by
  simp [coordinateVector, Module.Basis.equivFun_symm_apply]

variable {U : Type*} [CommRing U] [Algebra A U]
omit [Module.Free A M] in
theorem coordinateVector_natural (φ : T →ₐ[A] U) (x : Fin n → T) :
    map φ (coordinateVector b x) = coordinateVector b (fun j => φ (x j)) := by
  simp only [coordinateVector_eq_sum, map_sum, map_smul, map_tmul, map_one]

omit [Module.Free A M] in
@[simp] theorem coordinateVector_coordinates (v : T ⊗[A] M) :
    coordinateVector b ((b.baseChange T).equivFun v) = v :=
  (b.baseChange T).equivFun.symm_apply_apply v

omit [Module.Free A M] in
@[simp] theorem coordinates_coordinateVector (x : Fin n → T) :
    (b.baseChange T).equivFun (coordinateVector b x) = x :=
  (b.baseChange T).equivFun.apply_symm_apply x

/-- The normalized quadratic coordinate polynomial, using universal tensor coordinates. -/
def coordinatePolynomial (q : QuadraticForm A M) : MvPolynomial (Fin n) A :=
  quadratic q (coordinateVector b MvPolynomial.X)

/-- A literal quadratic polynomial with integral bilinear-representative coefficients. -/
theorem coordinatePolynomial_eq_sum (q : QuadraticForm A M) :
    coordinatePolynomial b q = ∑ j, ∑ k,
      MvPolynomial.C (representative q (b j) (b k)) * MvPolynomial.X j * MvPolynomial.X k := by
  simp [coordinatePolynomial, quadratic, LinearMap.BilinMap.toQuadraticMap_apply,
    coordinateVector_eq_sum, map_sum, Algebra.smul_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Evaluation recovers the quadratic scalar extension over every algebra. -/
theorem coordinatePolynomial_aeval (q : QuadraticForm A M) (x : Fin n → T) :
    MvPolynomial.aeval x (coordinatePolynomial b q) =
      quadratic q (coordinateVector b x) := by
  have h := quadratic_natural (MvPolynomial.aeval x) q
    (coordinateVector b MvPolynomial.X)
  rw [coordinateVector_natural] at h
  simpa only [MvPolynomial.aeval_X, coordinatePolynomial] using h.symm

end LocalDensityMass.ScalarExtension

namespace LocalDensityMass.PrincipalOpen
variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- Restriction of a localized polynomial-algebra point to its affine coordinates. -/
def coordinates (p : MvPolynomial (Fin n) A)
    (φ : Localization.Away p →ₐ[A] T) : Fin n → T :=
  fun j => φ (algebraMap (MvPolynomial (Fin n) A) (Localization.Away p) (MvPolynomial.X j))

theorem restriction_eq_aeval (p : MvPolynomial (Fin n) A)
    (φ : Localization.Away p →ₐ[A] T) :
    φ.comp (Algebra.algHom A _ _) = MvPolynomial.aeval (coordinates p φ) :=
  MvPolynomial.aeval_unique (φ.comp (Algebra.algHom A _ _))

theorem coordinates_unit (p : MvPolynomial (Fin n) A)
    (φ : Localization.Away p →ₐ[A] T) :
    IsUnit (MvPolynomial.aeval (coordinates p φ) p) := by
  rw [← restriction_eq_aeval]
  exact (IsLocalization.Away.algebraMap_isUnit p).map φ

/-- The unique localized evaluation at affine coordinates where p is a unit. -/
def lift (p : MvPolynomial (Fin n) A)
    (x : {x : Fin n → T // IsUnit (MvPolynomial.aeval x p)}) :
    Localization.Away p →ₐ[A] T where
  __ := IsLocalization.Away.lift p x.property
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) (Localization.Away p)]
    simp

@[simp] theorem lift_algebraMap (p : MvPolynomial (Fin n) A)
    (x : {x : Fin n → T // IsUnit (MvPolynomial.aeval x p)}) (f : MvPolynomial (Fin n) A) :
    lift p x (algebraMap _ _ f) = MvPolynomial.aeval x f :=
  IsLocalization.Away.lift_eq p x.property f

/-- The coordinate ring A[X_1,...,X_n][1/p] represents the principal-open point condition. -/
def pointEquiv (p : MvPolynomial (Fin n) A) :
    (Localization.Away p →ₐ[A] T) ≃
      {x : Fin n → T // IsUnit (MvPolynomial.aeval x p)} where
  toFun φ := ⟨coordinates p φ, coordinates_unit p φ⟩
  invFun := lift p
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers p)
    apply MvPolynomial.algHom_ext
    intro j
    change lift p _ (algebraMap _ _ (MvPolynomial.X j)) =
      φ (algebraMap _ _ (MvPolynomial.X j))
    simp [coordinates]
  right_inv x := by
    apply Subtype.ext
    funext j
    simp [coordinates]

/-- A principal open in finite affine space is a smooth, finitely presented algebra. -/
theorem smooth (p : MvPolynomial (Fin n) A) :
    Algebra.Smooth A (Localization.Away p) := by
  letI : Algebra.Smooth A (MvPolynomial (Fin n) A) := ⟨inferInstance, inferInstance⟩
  letI := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away p) p
  exact Algebra.Smooth.comp A (MvPolynomial (Fin n) A) (Localization.Away p)

end LocalDensityMass.PrincipalOpen

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- A coordinate polynomial for q_i=Q/(2π^i) on B_i. -/
def reflectionPolynomial : MvPolynomial (Fin n) A :=
  ScalarExtension.coordinatePolynomial (L.reflectionBasis π i hπ)
    (L.integralQuadratic π i hπ)

variable (T : Type*) [CommRing T] [Algebra A T]
/-- Affine coordinates satisfying the unit-locus equation. -/
structure ReflectionOpenPoint where
  coordinates : Fin n → T
  normUnit : Tˣ
  norm_eq : (normUnit : T) = MvPolynomial.aeval coordinates (L.reflectionPolynomial π i hπ)

/-- The affine unit locus is exactly the tensor reflection family. -/
def reflectionOpenPointEquiv : L.ReflectionOpenPoint π i hπ T ≃
    L.TensorReflectionPoint π i hπ T where
  toFun p :=
    { vector := ScalarExtension.coordinateVector (L.reflectionBasis π i hπ) p.coordinates
      normUnit := p.normUnit
      norm_eq := p.norm_eq.trans (ScalarExtension.coordinatePolynomial_aeval _ _ _) }
  invFun p :=
    { coordinates := ((L.reflectionBasis π i hπ).baseChange T).equivFun p.vector
      normUnit := p.normUnit
      norm_eq := by
        rw [reflectionPolynomial, ScalarExtension.coordinatePolynomial_aeval]
        rw [ScalarExtension.coordinateVector_coordinates]
        exact p.norm_eq }
  left_inv p := by cases p; simp only [ScalarExtension.coordinates_coordinateVector]
  right_inv p := by cases p; simp only [ScalarExtension.coordinateVector_coordinates]

/-- Storing a unit equal to q is equivalent to the unit-locus proposition. -/
def reflectionOpenUnitEquiv : L.ReflectionOpenPoint π i hπ T ≃
    {x : Fin n → T // IsUnit (MvPolynomial.aeval x (L.reflectionPolynomial π i hπ))} where
  toFun p := ⟨p.coordinates, p.norm_eq ▸ p.normUnit.isUnit⟩
  invFun x := ⟨x, x.property.unit, x.property.unit_spec⟩
  left_inv p := by
    have hu : (p.norm_eq ▸ p.normUnit.isUnit).unit = p.normUnit := by
      apply Units.ext
      exact (p.norm_eq ▸ p.normUnit.isUnit).unit_spec.trans p.norm_eq.symm
    cases p
    simp only at hu ⊢
    congr
  right_inv x := rfl

/-- Affine coordinate ring of the reflection principal open. -/
abbrev ReflectionOpenRing := Localization.Away (L.reflectionPolynomial π i hπ)

/-- Ring-valued points of the represented principal open are exactly the tensor family. -/
def reflectionOpenRepresented : (L.ReflectionOpenRing π i hπ →ₐ[A] T) ≃
    L.TensorReflectionPoint π i hπ T :=
  (PrincipalOpen.pointEquiv _).trans
    ((L.reflectionOpenUnitEquiv π i hπ T).symm.trans (L.reflectionOpenPointEquiv π i hπ T))

theorem reflectionOpenRepresented_vector (φ : L.ReflectionOpenRing π i hπ →ₐ[A] T) :
    (L.reflectionOpenRepresented π i hπ T φ).vector =
      ScalarExtension.coordinateVector (L.reflectionBasis π i hπ)
        (PrincipalOpen.coordinates (L.reflectionPolynomial π i hπ) φ) := rfl

/-- The norm unit is determined by the tensor vector, even over the zero algebra. -/
theorem tensorReflectionPoint_eq_of_vector_eq (p q : L.TensorReflectionPoint π i hπ T)
    (hv : p.vector = q.vector) : p = q := by
  have hu : p.normUnit = q.normUnit := by
    apply Units.ext
    exact p.norm_eq.trans ((congrArg (L.tensorNormalizedQuadratic π i hπ) hv).trans q.norm_eq.symm)
  cases p
  cases q
  cases hv
  cases hu
  rfl

variable {U : Type*} [CommRing U] [Algebra A U]
/-- The representing equivalence commutes with every coefficient algebra homomorphism. -/
theorem reflectionOpenRepresented_natural (ψ : T →ₐ[A] U)
    (φ : L.ReflectionOpenRing π i hπ →ₐ[A] T) :
    L.reflectionOpenRepresented π i hπ U (ψ.comp φ) =
      (L.reflectionOpenRepresented π i hπ T φ).map ψ := by
  apply L.tensorReflectionPoint_eq_of_vector_eq
  change ScalarExtension.coordinateVector _ (PrincipalOpen.coordinates _ (ψ.comp φ)) =
    ScalarExtension.map ψ (ScalarExtension.coordinateVector _ (PrincipalOpen.coordinates _ φ))
  rw [ScalarExtension.coordinateVector_natural]
  rfl

/-- The represented reflection open has a smooth finitely presented coordinate algebra. -/
theorem reflectionOpen_smooth : Algebra.Smooth A (L.ReflectionOpenRing π i hπ) :=
  PrincipalOpen.smooth _

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
/-- Each residual index determines an integral point of the reflection open. -/
theorem reflectionOpen_A_point (j : ℕ) (hj : j ∈ L.residualIndices D) :
    Nonempty (L.ReflectionOpenRing D.uniformizer j D.uniformizer_irreducible.ne_zero →ₐ[A] A) := by
  obtain ⟨p⟩ := L.tensorReflectionPoint_nonempty (T := A) D j hj
  exact ⟨(L.reflectionOpenRepresented _ _ _ A).symm p⟩

/-- A unit evaluation remains nonzero after any map to a field, also over F_2. -/
theorem reflectionPolynomial_map_ne_zero (j : ℕ) (hj : j ∈ L.residualIndices D)
    {K : Type*} [Field K] (f : A →+* K) :
    MvPolynomial.map f (L.reflectionPolynomial D.uniformizer j D.uniformizer_irreducible.ne_zero) ≠ 0 := by
  obtain ⟨φ⟩ := L.reflectionOpen_A_point D j hj
  let p := L.reflectionPolynomial D.uniformizer j D.uniformizer_irreducible.ne_zero
  let x := PrincipalOpen.coordinates p φ
  have hx : IsUnit (MvPolynomial.aeval x p) := PrincipalOpen.coordinates_unit p φ
  have he : MvPolynomial.eval (fun k => f (x k)) (MvPolynomial.map f p) =
      f (MvPolynomial.aeval x p) := by
    simpa using (MvPolynomial.map_aeval x f p).symm
  intro hp
  have hz : f (MvPolynomial.aeval x p) = 0 := by rw [← he, hp, map_zero]
  exact (hx.map f).ne_zero hz

/-- Every mapped field-coordinate open has a nonzero integral-domain coordinate ring. -/
theorem reflectionPolynomialOpen_domain (j : ℕ) (hj : j ∈ L.residualIndices D)
    {K : Type*} [Field K] (f : A →+* K) :
    IsDomain (Localization.Away (MvPolynomial.map f
      (L.reflectionPolynomial D.uniformizer j D.uniformizer_irreducible.ne_zero))) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (L.reflectionPolynomial_map_ne_zero D j hj f))

end LocalDensityMass.BasedLattice
