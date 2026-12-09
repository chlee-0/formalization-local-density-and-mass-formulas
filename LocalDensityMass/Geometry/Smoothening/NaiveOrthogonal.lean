import LocalDensityMass.Foundations.CommutativeAlgebra.PolynomialEquations
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.TensorReflection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Etale.Basic

/-! The affine scheme representing bilinear-form isometries.
Both inverse matrices are retained, so every algebra, including zero and nonflat
algebras, is allowed. No smooth orthogonal model is postulated. -/
noncomputable section
open Matrix Module TensorProduct CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.NaiveOrthogonal
variable {A : Type*} [CommRing A] {n : ℕ}

abbrev Variable (n : ℕ) := Bool × Fin n × Fin n
abbrev Equation (n : ℕ) := Fin 3 × Fin n × Fin n

def forward : Matrix (Fin n) (Fin n) (MvPolynomial (Variable n) A) :=
  fun j k => MvPolynomial.X (false, j, k)
def inverse : Matrix (Fin n) (Fin n) (MvPolynomial (Variable n) A) :=
  fun j k => MvPolynomial.X (true, j, k)

def equations (H : Matrix (Fin n) (Fin n) A) :
    Equation n → MvPolynomial (Variable n) A := fun e =>
  if e.1 = 0 then ((forward (A := A) (n := n)) * (inverse (A := A) (n := n)) - 1) e.2.1 e.2.2
  else if e.1 = 1 then ((inverse (A := A) (n := n)) * (forward (A := A) (n := n)) - 1) e.2.1 e.2.2
  else ((forward (A := A) (n := n)).transpose * H.map (MvPolynomial.C (σ := Variable n)) * (forward (A := A) (n := n)) - H.map (MvPolynomial.C (σ := Variable n))) e.2.1 e.2.2

abbrev Ring (H : Matrix (Fin n) (Fin n) A) := PolynomialEquations.Ring (equations H)

/-- Inverse matrices preserving the Gram, not only its diagonal. -/
structure Point (H : Matrix (Fin n) (Fin n) A) (T : Type*) [CommRing T] [Algebra A T] where
  matrix : Matrix (Fin n) (Fin n) T
  inverse : Matrix (Fin n) (Fin n) T
  mul_inverse : matrix * inverse = 1
  inverse_mul : inverse * matrix = 1
  gram_eq : matrix.transpose * H.map (algebraMap A T) * matrix = H.map (algebraMap A T)

variable (H : Matrix (Fin n) (Fin n) A) {T : Type*} [CommRing T] [Algebra A T]

def pointCoordinates (x : Point H T) : Variable n → T :=
  fun e => if e.1 then x.inverse e.2.1 e.2.2 else x.matrix e.2.1 e.2.2

theorem evaluation_equations (z : Variable n → T) (e : Equation n) :
    MvPolynomial.aeval z (equations H e) =
      if e.1 = 0 then
        ((Matrix.of (fun j k => z (false,j,k))) * (Matrix.of (fun j k => z (true,j,k))) - 1) e.2.1 e.2.2
      else if e.1 = 1 then
        ((Matrix.of (fun j k => z (true,j,k))) * (Matrix.of (fun j k => z (false,j,k))) - 1) e.2.1 e.2.2
      else
        ((Matrix.of (fun j k => z (false,j,k))).transpose * H.map (algebraMap A T) *
          (Matrix.of (fun j k => z (false,j,k))) - H.map (algebraMap A T)) e.2.1 e.2.2 := by
  rcases e with ⟨r,j,k⟩
  fin_cases r <;>
    simp [equations, forward, inverse, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, map_sum]

def solution (x : Point H T) : PolynomialEquations.Solution (equations H) T :=
  ⟨pointCoordinates H x, by
    rintro ⟨r,j,k⟩
    rw [evaluation_equations]
    fin_cases r
    · change (x.matrix * x.inverse - 1) j k = 0
      rw [x.mul_inverse, sub_self]; rfl
    · change (x.inverse * x.matrix - 1) j k = 0
      rw [x.inverse_mul, sub_self]; rfl
    · change (x.matrix.transpose * H.map (algebraMap A T) * x.matrix -
        H.map (algebraMap A T)) j k = 0
      rw [x.gram_eq, sub_self]; rfl⟩

/-- An algebra map out of the naive group coordinate ring. -/
def lift (x : Point H T) : Ring H →ₐ[A] T := PolynomialEquations.lift _ (solution H x)

@[simp] theorem lift_forward (x : Point H T) (j k : Fin n) :
    lift H x (Ideal.Quotient.mk _ (MvPolynomial.X (false,j,k))) = x.matrix j k := by
  change PolynomialEquations.lift (equations H) (solution H x)
    (Ideal.Quotient.mk _ (MvPolynomial.X _)) = _
  rw [PolynomialEquations.lift_mk, MvPolynomial.aeval_X]
  rfl
@[simp] theorem lift_inverse (x : Point H T) (j k : Fin n) :
    lift H x (Ideal.Quotient.mk _ (MvPolynomial.X (true,j,k))) = x.inverse j k := by
  change PolynomialEquations.lift (equations H) (solution H x)
    (Ideal.Quotient.mk _ (MvPolynomial.X _)) = _
  rw [PolynomialEquations.lift_mk, MvPolynomial.aeval_X]
  rfl

/-- Conversely every quotient point has literal inverse matrices and Gram equality. -/
def ofSolution (x : PolynomialEquations.Solution (equations H) T) : Point H T where
  matrix := Matrix.of (fun j k => x.val (false,j,k))
  inverse := Matrix.of (fun j k => x.val (true,j,k))
  mul_inverse := by
    ext j k
    have h := x.property (0,j,k)
    simpa [equations, forward, inverse, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, map_sum, sub_eq_zero] using h
  inverse_mul := by
    ext j k
    have h := x.property (1,j,k)
    simpa [equations, forward, inverse, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, map_sum, sub_eq_zero] using h
  gram_eq := by
    ext j k
    have h := x.property (2,j,k)
    simpa [equations, forward, inverse, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.transpose_apply, map_sum, sub_eq_zero] using h

@[ext] theorem Point.ext {x y : Point H T} (hm : x.matrix = y.matrix)
    (hi : x.inverse = y.inverse) : x = y := by
  cases x; cases y; cases hm; cases hi; rfl

def solutionEquiv : PolynomialEquations.Solution (equations H) T ≃ Point H T where
  toFun := ofSolution H
  invFun := solution H
  left_inv x := by
    apply Subtype.ext
    funext e
    rcases e with ⟨r,j,k⟩
    cases r <;> rfl
  right_inv x := by
    apply Point.ext <;> rfl

/-- Representation of inverse-matrix h isometries over every algebra. -/
def represented : (Ring H →ₐ[A] T) ≃ Point H T :=
  (PolynomialEquations.represented (equations H)).trans (solutionEquiv H)

@[simp] theorem represented_lift (x : Point H T) : represented H (lift H x) = x :=
  (represented H).apply_symm_apply x

section BilinearCoordinates
variable {M : Type*} [AddCommGroup M] [Module T M]
variable (b : Basis (Fin n) T M) (B : LinearMap.BilinForm T M)
variable (hB : B.toMatrix b = H.map (algebraMap A T))

/-- Inverse coordinates construct an integral linear automorphism. -/
def linearEquiv (x : Point H T) : M ≃ₗ[T] M where
  __ := Matrix.toLin b b x.matrix
  invFun := Matrix.toLin b b x.inverse
  left_inv y := by
    change (Matrix.toLin b b x.inverse) ((Matrix.toLin b b x.matrix) y) = y
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, x.inverse_mul]
    simp
  right_inv y := by
    change (Matrix.toLin b b x.matrix) ((Matrix.toLin b b x.inverse) y) = y
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b b b, x.mul_inverse]
    simp

include hB in
theorem linearEquiv_preserves (x : Point H T) (v w : M) :
    B (linearEquiv H b x v) (linearEquiv H b x w) = B v w := by
  have he : B.comp (Matrix.toLin b b x.matrix) (Matrix.toLin b b x.matrix) = B := by
    apply (LinearMap.BilinForm.toMatrix b).injective
    rw [LinearMap.BilinForm.toMatrix_comp b b, LinearMap.toMatrix_toLin b b,
      hB, x.gram_eq]
  exact congrArg (fun C : LinearMap.BilinForm T M => C v w) he

/-- Every h automorphism supplies both inverse matrices. No determinant premise. -/
def ofIsometry (e : M ≃ₗ[T] M) (he : ∀ v w, B (e v) (e w) = B v w) : Point H T where
  matrix := LinearMap.toMatrix b b e.toLinearMap
  inverse := LinearMap.toMatrix b b e.symm.toLinearMap
  mul_inverse := by
    rw [← LinearMap.toMatrix_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext; simp
    rw [h, LinearMap.toMatrix_id]
  inverse_mul := by
    rw [← LinearMap.toMatrix_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext; simp
    rw [h, LinearMap.toMatrix_id]
  gram_eq := by
    have h : B.comp e.toLinearMap e.toLinearMap = B := by ext; apply he
    have hm := congrArg (LinearMap.BilinForm.toMatrix b) h
    rw [LinearMap.BilinForm.toMatrix_comp b b, hB] at hm
    exact hm

/-- Finite-basis coordinate equations represent the bilinear isometries. -/
def isometriesEquiv : Point H T ≃
    {e : M ≃ₗ[T] M // ∀ v w, B (e v) (e w) = B v w} where
  toFun x := ⟨linearEquiv H b x, linearEquiv_preserves H b B hB x⟩
  invFun e := ofIsometry H b B hB e.val e.property
  left_inv x := by
    apply Point.ext
    · exact LinearMap.toMatrix_toLin b b x.matrix
    · change LinearMap.toMatrix b b (Matrix.toLin b b x.inverse) = x.inverse
      exact LinearMap.toMatrix_toLin b b x.inverse
  right_inv e := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact Matrix.toLin_toMatrix b b e.val.toLinearMap
end BilinearCoordinates

/-- Coefficient maps act on both matrices. -/
def Point.map {U : Type*} [CommRing U] [Algebra A U] (φ : T →ₐ[A] U)
    (x : Point H T) : Point H U where
  matrix := x.matrix.map φ
  inverse := x.inverse.map φ
  mul_inverse := by
    simpa only [Matrix.map_mul, Matrix.map_one φ (map_zero φ) (map_one φ)] using congrArg (fun M => M.map φ) x.mul_inverse
  inverse_mul := by
    simpa only [Matrix.map_mul, Matrix.map_one φ (map_zero φ) (map_one φ)] using congrArg (fun M => M.map φ) x.inverse_mul
  gram_eq := by
    have h := congrArg (fun M => M.map φ) x.gram_eq
    have hc : φ ∘ algebraMap A T = algebraMap A U := funext φ.commutes
    simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, hc] using h

theorem lift_natural {U : Type*} [CommRing U] [Algebra A U]
    (φ : T →ₐ[A] U) (x : Point H T) :
    φ.comp (lift H x) = lift H (x.map H φ) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨s,j,k⟩
  cases s <;> simp [Point.map]

theorem represented_natural {U : Type*} [CommRing U] [Algebra A U]
    (φ : T →ₐ[A] U) (f : Ring H →ₐ[A] T) :
    represented H (φ.comp f) = (represented H f).map H φ := by
  have hf : lift H (represented H f) = f := (represented H).symm_apply_apply f
  conv_lhs => rw [← hf, lift_natural, represented_lift]

/-- The equations are finite over a finite polynomial coordinate algebra. -/
theorem finiteType : Algebra.FiniteType A (Ring H) := by infer_instance

/-- The affine naive isometry scheme. -/
def scheme : Scheme := Spec (CommRingCat.of (Ring H))
def projection : scheme H ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring H)))

theorem projection_locallyOfFiniteType : LocallyOfFiniteType (projection H) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (finiteType H)

end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) {T : Type*} [CommRing T] [Algebra A T]

/-- The canonical tensor basis of the lattice, distinct from the B_i basis. -/
def tensorBasis (_L : BasedLattice A F n) : Basis (Fin n) T (T ⊗[A] (Fin n → A)) :=
  (Pi.basisFun A (Fin n)).baseChange T

theorem tensorPairing_matrix :
    (L.tensorPairing (T := T)).toMatrix (L.tensorBasis (T := T)) =
      L.gram.map (algebraMap A T) := by
  ext j k
  simp [tensorBasis, tensorPairing, LinearMap.BilinForm.toMatrix_apply,
    Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul,
    h, Matrix.toBilin'_apply, Pi.basisFun_apply, Pi.single_apply, Algebra.smul_def]

/-- The naive coordinate ring represents exactly the already constructed tensor h-group. -/
def naiveOrthogonalRepresented :
    (NaiveOrthogonal.Ring L.gram →ₐ[A] T) ≃ L.tensorOrthogonalGroup (T := T) :=
  (NaiveOrthogonal.represented L.gram).trans
    (NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
      (L.tensorPairing (T := T)) L.tensorPairing_matrix)

end LocalDensityMass.BasedLattice
