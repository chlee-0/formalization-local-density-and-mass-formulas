import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoalgebraCore
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGroupPointProductTest
import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness

/-! Every constructed finite coordinate subcomodule has a genuine scheme
representation. Matrix multiplication is derived from the already proved whole
coefficient coproduct, without assuming faithfulness or finite type of R. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteCoordinateRepresentation
open AffineEtaleReduction AffineFiniteCoalgebraCore
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)
local instance finiteCarrier : Module.Finite k (carrier (k := k) R s) :=
  FiniteCoordinateSubcomodule.carrier_finite _ _

/-- The counit of every whole matrix coefficient. -/
theorem counit_entry (i j : Fin (dimension (k := k) R s)) :
    counit (A := k) R (entry (k := k) R s i j) = if i = j then 1 else 0 := by
  have hc := congrArg (fun v : carrier (k := k) R s => (basis (k := k) R s).repr v i)
    (FiniteCoordinateSubcomodule.coaction_counit _ s
      (AffineFiniteCoordinate.delta_coassoc (k := k) R)
      (AffineFiniteCoordinate.epsilon (k := k) R) (AffineFiniteCoordinate.epsilon_delta (k := k) R)
      (basis (k := k) R s j))
  have he (z : carrier (k := k) R s ⊗[k] R) :
      (basis (k := k) R s).repr (FiniteCoordinateSubcomodule.slice
        (AffineFiniteCoordinate.epsilon (k := k) R) z) i =
      counit (A := k) R (FiniteCoactionCoefficients.coefficient (basis (k := k) R s) i z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul v r => simp [FiniteCoactionCoefficients.coefficient_tmul,Algebra.smul_def,mul_comm]
  change (basis (k := k) R s).repr (FiniteCoordinateSubcomodule.slice
    (AffineFiniteCoordinate.epsilon (k := k) R) (coaction R s (basis (k := k) R s j))) i =
    (basis (k := k) R s).repr (basis (k := k) R s j) i at hc
  rw [he] at hc
  simpa [entry,coaction,Basis.repr_self,Finsupp.single_apply,eq_comm] using hc

variable (T : Type u) [CommRing T] [Algebra k T]
/-- All coaction coefficients evaluated at the same group point. -/
def matrix (p : affine (A := k) T ⟶ affine (A := k) R) :
    Matrix (Fin (dimension (k := k) R s)) (Fin (dimension (k := k) R s)) T :=
  fun i j => coordinates R p (entry (k := k) R s i j)

@[simp] theorem matrix_one : matrix (k := k) R s T 1 = 1 := by
  classical
  ext i j
  simp [matrix,coordinates_one,counit_entry,Matrix.one_apply]

/-- Whole coefficient coproducts give multiplication on every algebra, including
zero and nonreduced algebras. No field-point detection is used. -/
theorem matrix_mul (p q : affine (A := k) T ⟶ affine (A := k) R) :
    matrix (k := k) R s T (p*q) = matrix (k := k) R s T p * matrix (k := k) R s T q := by
  ext i j
  change coordinates R (p*q) (entry (k := k) R s i j) = _
  rw [coordinates_mul]
  simp only [AlgHom.comp_apply,delta_entry,map_sum,Algebra.TensorProduct.lift_tmul,
    Matrix.mul_apply,matrix]

/-- Both inverse arrays are obtained from the group inverse. -/
def matrixPoint (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.Point (0 : Matrix (Fin (dimension (k := k) R s)) (Fin (dimension (k := k) R s)) k) T where
  matrix := matrix R s T p
  inverse := matrix R s T p⁻¹
  mul_inverse := by rw [← matrix_mul,mul_inv_cancel,matrix_one]
  inverse_mul := by rw [← matrix_mul,inv_mul_cancel,matrix_one]
  gram_eq := by simp

def matrixHom : (affine (A := k) T ⟶ affine (A := k) R) →*
    NaiveOrthogonal.Point (0 : Matrix (Fin (dimension (k := k) R s)) (Fin (dimension (k := k) R s)) k) T where
  toFun := matrixPoint R s T
  map_one' := by
    apply NaiveOrthogonal.Point.ext
    · exact matrix_one R s T
    · change matrix R s T (1 : affine (A := k) T ⟶ affine (A := k) R)⁻¹ = 1
      rw [inv_one,matrix_one]
  map_mul' p q := by
    apply NaiveOrthogonal.Point.ext
    · exact matrix_mul R s T p q
    · change matrix R s T (p*q)⁻¹ = _
      rw [mul_inv_rev,matrix_mul]
      rfl

/-- Scalar change retains both inverse arrays and all coefficients. -/
theorem matrixPoint_natural {U : Type u} [CommRing U] [Algebra k U] (f : T →ₐ[k] U)
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    matrixPoint R s U (pointsMap R f p) = (matrixPoint R s T p).map 0 f := by
  apply NaiveOrthogonal.Point.ext
  · ext i j
    exact congrArg (fun g : R →ₐ[k] U => g (entry (k := k) R s i j)) (coordinates_comp R f p)
  · change matrix R s U (pointsMap R f p)⁻¹ = _
    rw [← map_inv (pointsMap R f)]
    ext i j
    exact congrArg (fun g : R →ₐ[k] U => g (entry (k := k) R s i j)) (coordinates_comp R f p⁻¹)

abbrev glRing := NaiveOrthogonal.Ring
  (0 : Matrix (Fin (dimension (k := k) R s)) (Fin (dimension (k := k) R s)) k)
abbrev glObject := Unitriangular.glObject k (dimension (k := k) R s)
local instance targetGroup : GrpObj (glObject (k := k) R s) := NaiveOrthogonal.groupObject 0

/-- Universal coordinate morphism, not a representation certificate. -/
def glCoordinates : glRing (k := k) R s →ₐ[k] R :=
  NaiveOrthogonal.lift 0 (matrixPoint R s R (𝟙 _))

theorem glCoordinates_natural (p : affine (A := k) T ⟶ affine (A := k) R) :
    (coordinates R p).comp (glCoordinates R s) = NaiveOrthogonal.lift 0 (matrixPoint R s T p) := by
  rw [glCoordinates,NaiveOrthogonal.lift_natural,← matrixPoint_natural]
  congr 2
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap (coordinates R p) ≫ 𝟙 _) = coordinates R p
  simp

def morphism : affine (A := k) R ⟶ glObject (k := k) R s := affineMap (glCoordinates R s)

/-- The represented morphism has the literal coefficient matrices on every algebra. -/
theorem morphism_points (p : affine (A := k) T ⟶ affine (A := k) R) :
    NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ morphism R s) = matrixPoint R s T p := by
  have h : p ≫ morphism R s = NaiveOrthogonal.affinePoint 0
      (NaiveOrthogonal.lift 0 (matrixPoint R s T p)) := by
    rw [← glCoordinates_natural]
    change p ≫ affineMap (glCoordinates R s) = affineMap ((coordinates R p).comp (glCoordinates R s))
    rw [affineMap_comp,affineMap_coordinates]
  calc
    _ = NaiveOrthogonal.affinePointsMulEquiv 0 T (NaiveOrthogonal.affinePoint 0
        (NaiveOrthogonal.lift 0 (matrixPoint R s T p))) :=
      congrArg (NaiveOrthogonal.affinePointsMulEquiv 0 T) h
    _ = _ := by rw [NaiveOrthogonal.affinePointsMulEquiv_affinePoint,NaiveOrthogonal.represented_lift]

/-- Matrices on every scheme test are evaluation of the same universal
coordinates in Gamma(X); Gamma(X) has no extra geometry premise. -/
theorem morphism_scheme_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) R) :
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ morphism R s) =
      matrixPoint R s (NaiveOrthogonal.globalRing X)
        (affineMap (NaiveOrthogonal.affineOverHomEquiv R X p)) := by
  change NaiveOrthogonal.represented 0
    (NaiveOrthogonal.affineOverHomEquiv (glRing (k := k) R s) X (p ≫ affineMap (glCoordinates R s))) = _
  rw [SmoothSchemeCenterFactorization.coordinates_postcompose]
  have h := glCoordinates_natural R s (NaiveOrthogonal.globalRing X)
    (affineMap (NaiveOrthogonal.affineOverHomEquiv R X p))
  rw [coordinates_affineMap] at h
  rw [h,NaiveOrthogonal.represented_lift]

/-- True categorical group compatibility follows on the entire universal pair. -/
theorem morphism_isMonHom : IsMonHom (morphism (k := k) R s) := by
  apply AffineGroupTest.isMonHom_of_point_products R
  intro T _ _ p q
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 T).injective
  have hp := morphism_points R s T p
  have hq := morphism_points R s T q
  have hm := (NaiveOrthogonal.affinePointsMulEquiv 0 T).map_mul
    (p ≫ morphism R s) (q ≫ morphism R s)
  exact (morphism_points R s T (p*q)).trans
    (((matrixHom R s T).map_mul p q).trans
      ((congrArg₂ (fun x y => x*y) hp hq).symm.trans hm.symm))

/-- Finite scheme representation on the same constructed carrier. No
faithfulness, stability or invariant-vector premise is received. -/
def representation : SchemeLinear.Representation (affine (A := k) R) (basis (k := k) R s) where
  morphism := morphism R s
  isMonHom := morphism_isMonHom R s

/-- Exact tensor evaluation of each matrix coordinate, before scalar extension. -/
theorem evaluated_coefficient (f : R →ₐ[k] T) (i : Fin (dimension (k := k) R s))
    (z : carrier (k := k) R s ⊗[k] R) :
    ((basis (k := k) R s).baseChange T).repr
      (TensorProduct.comm k (carrier (k := k) R s) T (TensorProduct.map LinearMap.id f.toLinearMap z)) i =
    f (FiniteCoactionCoefficients.coefficient (basis (k := k) R s) i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul v r => simp [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_comm]

/-- The scheme representation agrees with the entire coaction
operator, not just its values over fields. -/
theorem operators_eq (p : affine (A := k) T ⟶ affine (A := k) R) :
    SchemeLinear.operators _ (basis (k := k) R s) (representation R s) T p =
      (((TensorProduct.comm k (carrier (k := k) R s) T).toLinearMap.comp
        (TensorProduct.map LinearMap.id (coordinates R p).toLinearMap)).comp
          (coaction R s)).liftBaseChange T := by
  apply (LinearMap.toMatrix ((basis (k := k) R s).baseChange T)
    ((basis (k := k) R s).baseChange T)).injective
  rw [SchemeLinear.operators_toLin,LinearMap.toMatrix_toLin]
  change (NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ morphism R s)).matrix = _
  rw [morphism_points]
  ext i j
  simp only [LinearMap.toMatrix_apply]
  change coordinates R p (entry (k := k) R s i j) =
    ((basis (k := k) R s).baseChange T).repr
      ((((TensorProduct.comm k (carrier (k := k) R s) T).toLinearMap.comp
        (TensorProduct.map LinearMap.id (coordinates R p).toLinearMap)).comp
          (coaction R s)).liftBaseChange T (((basis (k := k) R s).baseChange T) j)) i
  simp only [Basis.baseChange_apply,LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply]
  exact (evaluated_coefficient R s T (coordinates R p) i _).symm
end LocalDensityMass.FiniteCoordinateRepresentation

namespace LocalDensityMass.FiniteCoordinateModel
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (E : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj E] [IsAffine E.left] (s : Finset (NaiveOrthogonal.globalRing E))
local instance coordinateGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  AffineFieldFlat.coordinateGroup E
abbrev basis := AffineFiniteCoalgebraCore.basis (k := k) (NaiveOrthogonal.globalRing E) s
local instance targetGroup : GrpObj (FiniteCoordinateRepresentation.glObject (k := k)
    (NaiveOrthogonal.globalRing E) s) := NaiveOrthogonal.groupObject 0

/-- The affine group inherits the constructed representation
through its Gamma-Spec isomorphism, with the same finite basis. -/
def representation : SchemeLinear.Representation E (basis (k := k) E s) := by
  let ρ := FiniteCoordinateRepresentation.representation (k := k) (NaiveOrthogonal.globalRing E) s
  letI : IsMonHom (ComponentAffine.globalIso E).hom := CategoryTheory.isMonHom_ofIso _
  exact ⟨(ComponentAffine.globalIso E).hom ≫ ρ.morphism,CategoryTheory.instIsMonHomComp _ _⟩

/-- Whole group operators are the coaction translations. -/
theorem operators_eq (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ E) :
    SchemeLinear.operators E (basis (k := k) E s) (representation E s) T p =
      (((TensorProduct.comm k (AffineFiniteCoalgebraCore.carrier (k := k) (NaiveOrthogonal.globalRing E) s) T).toLinearMap.comp
        (TensorProduct.map LinearMap.id (coordinates (NaiveOrthogonal.globalRing E)
          (p ≫ (ComponentAffine.globalIso E).hom)).toLinearMap)).comp
        (AffineFiniteCoalgebraCore.coaction (k := k) (NaiveOrthogonal.globalRing E) s)).liftBaseChange T :=
  FiniteCoordinateRepresentation.operators_eq (k := k) (NaiveOrthogonal.globalRing E) s T
    (p ≫ (ComponentAffine.globalIso E).hom)
/-- Entire represented operator on an arbitrary scheme test, using its GL matrices and the whole Gamma(X)-extended carrier. -/
def schemeOperator (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    Module.End (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.globalRing X ⊗[k] AffineFiniteCoalgebraCore.carrier (k := k) (NaiveOrthogonal.globalRing E) s) :=
  Matrix.toLin ((basis (k := k) E s).baseChange (NaiveOrthogonal.globalRing X))
    ((basis (k := k) E s).baseChange (NaiveOrthogonal.globalRing X))
    (NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ (representation E s).morphism)).matrix

/-- The all-scheme represented action equals the full coaction evaluation. No affine-test or reduced-Gamma replacement occurs. -/
theorem schemeOperator_eq (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    schemeOperator E s X p =
      (((TensorProduct.comm k (AffineFiniteCoalgebraCore.carrier (k := k) (NaiveOrthogonal.globalRing E) s)
          (NaiveOrthogonal.globalRing X)).toLinearMap.comp
        (TensorProduct.map LinearMap.id (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) X
          (p ≫ (ComponentAffine.globalIso E).hom)).toLinearMap)).comp
        (AffineFiniteCoalgebraCore.coaction (k := k) (NaiveOrthogonal.globalRing E) s)).liftBaseChange
          (NaiveOrthogonal.globalRing X) := by
  change Matrix.toLin _ _ (NaiveOrthogonal.schemePointsMulEquiv 0 X
    ((p ≫ (ComponentAffine.globalIso E).hom) ≫
      FiniteCoordinateRepresentation.morphism (k := k) (NaiveOrthogonal.globalRing E) s)).matrix = _
  rw [FiniteCoordinateRepresentation.morphism_scheme_points]
  have h := FiniteCoordinateRepresentation.operators_eq (k := k) (NaiveOrthogonal.globalRing E) s
    (NaiveOrthogonal.globalRing X)
    (affineMap (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) X
      (p ≫ (ComponentAffine.globalIso E).hom)))
  rw [coordinates_affineMap] at h
  rw [← h,SchemeLinear.operators_toLin]
  congr 1
  exact congrArg NaiveOrthogonal.Point.matrix (FiniteCoordinateRepresentation.morphism_points (k := k) (NaiveOrthogonal.globalRing E) s
    (NaiveOrthogonal.globalRing X)
    (affineMap (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) X
      (p ≫ (ComponentAffine.globalIso E).hom)))).symm
end LocalDensityMass.FiniteCoordinateModel
