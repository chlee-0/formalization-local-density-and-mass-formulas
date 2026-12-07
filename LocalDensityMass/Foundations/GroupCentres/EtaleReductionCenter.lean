import LocalDensityMass.Foundations.Smoothness.EtaleReductionFamily

/-! Coordinate operations on the finite étale reduction center, after
base change to the chosen field. No scalar-surjectivity premise is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (K : Type u) [Field K] [Algebra A K]

-- Explicit existing ring structures keep nested quotient/tensor inference bounded.
local instance fiberCommRing : CommRing (FiberRing H F K) := Algebra.TensorProduct.instCommRing
local instance centerCommRing : CommRing (CenterRing H F K) := Ideal.Quotient.commRing _

variable {T : Type*} [CommRing T] [Algebra A T] [Algebra K T] [IsScalarTower A K T]

/-- Scalar extension of the closure point, with no flatness requirement. -/
def scalarPoint (x : Point H F T) : FiberRing H F K →ₐ[K] T :=
  Algebra.TensorProduct.lift (Algebra.ofId K T) x.coordinates (fun _ _ => Commute.all _ _)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem scalarPoint_tmul (x : Point H F T) (k : K) (r : CoordinateRing H F) :
    scalarPoint H F K x (k ⊗ₜ[A] r) = algebraMap K T k * x.coordinates r := rfl

variable {U : Type*} [CommRing U] [Algebra A U] [Algebra K U] [IsScalarTower A K U]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem scalarPoint_natural (φ : T →ₐ[K] U) (x : Point H F T) :
    φ.comp (scalarPoint H F K x) =
      scalarPoint H F K (Point.map H F (φ.restrictScalars A) x) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r => simp only [AlgHom.comp_apply, scalarPoint_tmul, map_mul, φ.commutes]; rfl
  | add z w hz hw => simp only [map_add, hz, hw]

theorem point_map_inv {T' U' : Type*} [CommRing T'] [CommRing U']
    [Algebra A T'] [Algebra A U'] (φ : T' →ₐ[A] U') (x : Point H F T') :
    Point.map H F φ x⁻¹ = (Point.map H F φ x)⁻¹ :=
  (Point.mapHom H F φ).map_inv x

/-- The universal center point is an h closure point. -/
def universalPoint : Point H F (CenterRing H F K) :=
  ⟨((quotient H F K).restrictScalars A).comp Algebra.TensorProduct.includeRight⟩

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[simp] theorem centerPoint_universal (x : Lift H F K) :
    Point.map H F ((centerPoint H F K x).restrictScalars A) (universalPoint H F K) =
      x.reduce H F := by
  apply Point.ext H F
  ext r
  simp only [Point.map, universalPoint, AlgHom.comp_apply]
  change evaluation H F K x (1 ⊗ₜ[A] r) = _
  rw [evaluation_tmul, one_mul]
  rfl

/-- Product coordinates on the scalar-extended fiber, evaluated in the two
quotient factors. Tensor base is K, not A. -/
def productCoordinates : FiberRing H F K →ₐ[K]
    (CenterRing H F K ⊗[K] CenterRing H F K) :=
  scalarPoint H F K
    (Point.map H F ((Algebra.TensorProduct.includeLeft : CenterRing H F K →ₐ[K]
      (CenterRing H F K ⊗[K] CenterRing H F K)).restrictScalars A) (universalPoint H F K) *
    Point.map H F (Algebra.TensorProduct.includeRight.restrictScalars A) (universalPoint H F K))

/-- Literal paired evaluations are evaluations of the constructed tensor lift. -/
theorem productCoordinates_evaluation (x y : Lift H F K) :
    (Algebra.TensorProduct.lift (centerPoint H F K x) (centerPoint H F K y)
      (fun _ _ => Commute.all _ _)).comp (productCoordinates H F K) =
      evaluation H F K (x.product H F K y) := by
  let φ := Algebra.TensorProduct.lift (centerPoint H F K x) (centerPoint H F K y)
    (fun _ _ => Commute.all _ _)
  rw [productCoordinates, scalarPoint_natural, point_map_mul]
  have hx : Point.map H F (φ.restrictScalars A)
      (Point.map H F ((Algebra.TensorProduct.includeLeft : CenterRing H F K →ₐ[K]
        (CenterRing H F K ⊗[K] CenterRing H F K)).restrictScalars A)
        (universalPoint H F K)) = x.reduce H F := by
    calc
      _ = Point.map H F ((centerPoint H F K x).restrictScalars A) (universalPoint H F K) := by
        apply Point.ext H F
        ext r
        simp only [Point.map, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
          map_one, mul_one, φ]
      _ = _ := centerPoint_universal H F K x
  have hy : Point.map H F (φ.restrictScalars A)
      (Point.map H F (Algebra.TensorProduct.includeRight.restrictScalars A)
        (universalPoint H F K)) = y.reduce H F := by
    calc
      _ = Point.map H F ((centerPoint H F K y).restrictScalars A) (universalPoint H F K) := by
        apply Point.ext H F
        ext r
        simp only [Point.map, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
          map_one, one_mul, φ]
      _ = _ := centerPoint_universal H F K y
  change scalarPoint H F K (_ * _) = _
  rw [hx, hy, ← Lift.product_reduce H F K x y]
  rfl

/-- Genuine tensor coideal equation for the entire finite étale family. The
caller supplies no surjectivity A→K, common-extension or tensor separation. -/
theorem productCoordinates_zero {r : FiberRing H F K} (hr : r ∈ ideal H F K) :
    productCoordinates H F K r = 0 := by
  apply centerTensor_separates H F K
  intro x y
  exact (AlgHom.congr_fun (productCoordinates_evaluation H F K x y) r).trans
    ((mem_ideal H F K r).mp hr (x.product H F K y))

/-- Descended product coordinate map. -/
def centerComultiplication : CenterRing H F K →ₐ[K]
    (CenterRing H F K ⊗[K] CenterRing H F K) :=
  Ideal.Quotient.liftₐ _ (productCoordinates H F K) (fun _ hr => productCoordinates_zero H F K hr)

@[simp] theorem centerComultiplication_quotient :
    (centerComultiplication H F K).comp (quotient H F K) = productCoordinates H F K := by
  ext r
  rfl

/-- Inverse coordinates after scalar extension. -/
def inverseCoordinates : FiberRing H F K →ₐ[K] CenterRing H F K :=
  scalarPoint H F K (universalPoint H F K)⁻¹

theorem inverseCoordinates_zero {r : FiberRing H F K} (hr : r ∈ ideal H F K) :
    inverseCoordinates H F K r = 0 := by
  apply centerPoint_separates H F K
  intro x
  have he : (centerPoint H F K x).comp (inverseCoordinates H F K) =
      evaluation H F K (x.inverse H F) := by
    rw [inverseCoordinates, scalarPoint_natural,
      point_map_inv,
      centerPoint_universal, ← Lift.inverse_reduce]
    rfl
  exact (AlgHom.congr_fun he r).trans ((mem_ideal H F K r).mp hr _)

def centerCoinverse : CenterRing H F K →ₐ[K] CenterRing H F K :=
  Ideal.Quotient.liftₐ _ (inverseCoordinates H F K) (fun _ hr => inverseCoordinates_zero H F K hr)

/-- Identity scalar evaluation is one of the finite étale lifts. -/
def centerCounit : CenterRing H F K →ₐ[K] K := centerPoint H F K (identityLift H F K)

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
