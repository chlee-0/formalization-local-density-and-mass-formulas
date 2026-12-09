import LocalDensityMass.Foundations.Representations.AffineFiniteCoordinateAction

/-! Matrices of the same finite coordinate coaction, on every scalar algebra.
Zero Gram imposes exactly the two inverse-matrix equations of GL. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
local instance finiteCarrier : Module.Finite k (carrier (k := k) R) := carrier_finite (k := k) R

/-- A basis of the constructed carrier; zero dimension is allowed. -/
def basis : Basis (Fin (Module.finrank k (carrier (k := k) R))) k (carrier (k := k) R) :=
  Module.finBasis k _

abbrev dimension := Module.finrank k (carrier (k := k) R)
abbrev glRing := NaiveOrthogonal.Ring (0 : Matrix (Fin (dimension (k := k) R)) (Fin (dimension (k := k) R)) k)

variable (T : Type u) [CommRing T] [Algebra k T]
/-- Matrices retain both inverse operators on the same scalar extension. -/
def matrixPoint (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.Point (0 : Matrix (Fin (dimension (k := k) R)) (Fin (dimension (k := k) R)) k) T where
  matrix := LinearMap.toMatrix ((basis (k := k) R).baseChange T) ((basis (k := k) R).baseChange T)
    (action (k := k) R T p)
  inverse := LinearMap.toMatrix ((basis (k := k) R).baseChange T) ((basis (k := k) R).baseChange T)
    (action (k := k) R T p⁻¹)
  mul_inverse := by
    rw [← LinearMap.toMatrix_comp]
    change LinearMap.toMatrix _ _ (action (k := k) R T p * action (k := k) R T p⁻¹) = 1
    rw [← action_mul,mul_inv_cancel,action_one]
    exact LinearMap.toMatrix_id ((basis (k := k) R).baseChange T)
  inverse_mul := by
    rw [← LinearMap.toMatrix_comp]
    change LinearMap.toMatrix _ _ (action (k := k) R T p⁻¹ * action (k := k) R T p) = 1
    rw [← action_mul,inv_mul_cancel,action_one]
    exact LinearMap.toMatrix_id ((basis (k := k) R).baseChange T)
  gram_eq := by simp

/-- A genuine group homomorphism to the represented GL point group. -/
def matrixRepresentation : (affine (A := k) T ⟶ affine (A := k) R) →*
    NaiveOrthogonal.Point (0 : Matrix (Fin (dimension (k := k) R)) (Fin (dimension (k := k) R)) k) T where
  toFun := matrixPoint (k := k) R T
  map_one' := by
    apply NaiveOrthogonal.Point.ext
    · change LinearMap.toMatrix _ _ (action (k := k) R T 1) = 1
      rw [action_one]
      exact LinearMap.toMatrix_id ((basis (k := k) R).baseChange T)
    · change LinearMap.toMatrix _ _ (action (k := k) R T (1 : affine (A := k) T ⟶ affine (A := k) R)⁻¹) = 1
      rw [inv_one,action_one]
      exact LinearMap.toMatrix_id ((basis (k := k) R).baseChange T)
  map_mul' p q := by
    apply NaiveOrthogonal.Point.ext
    · change LinearMap.toMatrix _ _ (action (k := k) R T (p*q)) = _
      rw [action_mul]
      exact LinearMap.toMatrix_comp _ _ _ _ _
    · change LinearMap.toMatrix _ _ (action (k := k) R T (p*q)⁻¹) = _
      rw [mul_inv_rev,action_mul]
      exact LinearMap.toMatrix_comp _ _ _ _ _

theorem matrixRepresentation_injective : Function.Injective (matrixRepresentation (k := k) R T) := by
  intro p q hpq
  apply representation_injective (k := k) R T
  exact (LinearMap.toMatrix ((basis (k := k) R).baseChange T)
    ((basis (k := k) R).baseChange T)).injective (congrArg NaiveOrthogonal.Point.matrix hpq)

/-- Scalar change on the finite tensor basis retains all coefficient values. -/
theorem basis_scalar_repr {S : Type u} [CommRing S] [Algebra k S] (f : T →ₐ[k] S)
    (z : T ⊗[k] carrier (k := k) R) (i : Fin (dimension (k := k) R)) :
    ((basis (k := k) R).baseChange S).repr (ScalarExtension.map f z) i =
      f (((basis (k := k) R).baseChange T).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul c v => simp [Basis.baseChange_repr_tmul,ScalarExtension.map_tmul]

/-- Both matrices commute with every receiving algebra map. -/
theorem matrixPoint_natural {S : Type u} [CommRing S] [Algebra k S] (f : T →ₐ[k] S)
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    matrixPoint (k := k) R S (pointsMap R f p) =
      (matrixPoint (k := k) R T p).map 0 f := by
  have hm (q : affine (A := k) T ⟶ affine (A := k) R) :
      LinearMap.toMatrix ((basis (k := k) R).baseChange S) ((basis (k := k) R).baseChange S)
        (action (k := k) R S (pointsMap R f q)) =
      (LinearMap.toMatrix ((basis (k := k) R).baseChange T) ((basis (k := k) R).baseChange T)
        (action (k := k) R T q)).map f := by
    ext i j
    simp only [LinearMap.toMatrix_apply,Matrix.map_apply,Basis.baseChange_apply]
    have h := action_natural (k := k) R T f q (1 ⊗ₜ[k] (basis (k := k) R) j)
    simp only [ScalarExtension.map_tmul,map_one] at h
    rw [← h,basis_scalar_repr]
  apply NaiveOrthogonal.Point.ext
  · exact hm p
  · change LinearMap.toMatrix _ _ (action (k := k) R S (pointsMap R f p)⁻¹) = _
    rw [← map_inv (pointsMap R f)]
    exact hm p⁻¹

/-- Evaluate the represented GL at the universal coordinate point. -/
def glCoordinates : glRing (k := k) R →ₐ[k] R :=
  NaiveOrthogonal.lift 0 (matrixPoint (k := k) R R (𝟙 _))

/-- The represented map evaluates to precisely the same finite-space action. -/
theorem glCoordinates_natural (p : affine (A := k) T ⟶ affine (A := k) R) :
    (coordinates R p).comp (glCoordinates (k := k) R) =
      NaiveOrthogonal.lift 0 (matrixPoint (k := k) R T p) := by
  rw [glCoordinates,NaiveOrthogonal.lift_natural,← matrixPoint_natural]
  congr 2
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap (coordinates R p) ≫ 𝟙 _) = coordinates R p
  simp
end LocalDensityMass.AffineFiniteCoordinate
