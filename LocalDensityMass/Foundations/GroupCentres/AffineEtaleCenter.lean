import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! Coideal equations and descended coordinates for full finite étale
reduction centers of affine groups. No scalar-surjectivity or coideal
certificate is supplied; evaluations of the constructed tensor lifts detect
product coordinates over the chosen scalar field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable (K : Type u) [Field K] [Algebra A K]
local instance fiberCoordinateCommRing : CommRing (FiberRing (A := A) R K) :=
  Algebra.TensorProduct.instCommRing
local instance centerCoordinateCommRing : CommRing (CenterRing (A := A) R K) :=
  Ideal.Quotient.commRing _

local instance centerTensorCoordinateCommRing : CommRing
    (CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K) :=
  Algebra.TensorProduct.instCommRing

def quotient : FiberRing (A := A) R K →ₐ[K] CenterRing (A := A) R K :=
  Ideal.Quotient.mkₐ K (ideal (A := A) R K)

variable {T U V : Type u} [CommRing T] [CommRing U] [CommRing V]
  [Algebra A T] [Algebra A U] [Algebra A V]

/-- Exact composition of scalar maps on categorical affine group points. -/
theorem pointsMap_comp (f : T →ₐ[A] U) (g : U →ₐ[A] V)
    (x : affine (A := A) T ⟶ affine (A := A) R) :
    pointsMap R g (pointsMap R f x) = pointsMap R (g.comp f) x := by
  change affineMap g ≫ (affineMap f ≫ x) = affineMap (g.comp f) ≫ x
  rw [← Category.assoc, ← affineMap_comp]

variable [Algebra K T] [Algebra K U] [IsScalarTower A K T] [IsScalarTower A K U]

/-- Scalar extension of an affine scheme point. -/
def scalarPoint (x : affine (A := A) T ⟶ affine (A := A) R) :
    FiberRing (A := A) R K →ₐ[K] T :=
  Algebra.TensorProduct.lift (Algebra.ofId K T) (coordinates R x) (fun _ _ => Commute.all _ _)

omit [GrpObj (affine (A := A) R)] in
@[simp] theorem scalarPoint_tmul (x : affine (A := A) T ⟶ affine (A := A) R)
    (k : K) (r : R) :
    scalarPoint R K x (k ⊗ₜ[A] r) = algebraMap K T k * coordinates R x r := rfl

/-- Natural coordinates over all scalar algebras, including zero/nonflat targets. -/
theorem scalarPoint_natural (f : T →ₐ[K] U)
    (x : affine (A := A) T ⟶ affine (A := A) R) :
    f.comp (scalarPoint R K x) = scalarPoint R K (pointsMap R (f.restrictScalars A) x) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k r =>
    simp only [AlgHom.comp_apply, scalarPoint_tmul, map_mul, f.commutes,
      pointsMap, MonoidHom.coe_mk, OneHom.coe_mk, coordinates_comp,
      AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The universal point is the quotient inclusion in the affine group. -/
def universalPoint : affine (A := A) (CenterRing (A := A) R K) ⟶ affine (A := A) R :=
  affineMap (((quotient (A := A) R K).restrictScalars A).comp Algebra.TensorProduct.includeRight)

@[simp] theorem centerPoint_universal (x : Lift (A := A) R K) :
    pointsMap R ((centerPoint R K x).restrictScalars A) (universalPoint (A := A) R K) =
      x.reduce R := by
  apply (coordinatesEquiv R).injective
  change coordinates R (affineMap _ ≫ universalPoint R K) = _
  rw [coordinates_comp]
  ext r
  simp only [universalPoint, coordinates_affineMap, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
  change evaluation R K x (1 ⊗ₜ[A] r) = coordinates R (x.reduce R) r
  change 1 * coordinates R (x.reduce R) r = _
  exact one_mul _

/-- Product coordinates evaluated in two literal quotient factors, tensoring over K. -/
def productCoordinates : FiberRing (A := A) R K →ₐ[K]
    (CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K) :=
  scalarPoint R K
    (pointsMap R ((Algebra.TensorProduct.includeLeft : CenterRing (A := A) R K →ₐ[K]
      (CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K)).restrictScalars A)
        (universalPoint (A := A) R K) *
      pointsMap R (Algebra.TensorProduct.includeRight.restrictScalars A)
        (universalPoint (A := A) R K))

/-- Paired field evaluations coincide with the common tensor-algebra lift. -/
theorem productCoordinates_evaluation (x y : Lift (A := A) R K) :
    (Algebra.TensorProduct.lift (centerPoint R K x) (centerPoint R K y)
      (fun _ _ => Commute.all _ _)).comp (productCoordinates (A := A) R K) =
      evaluation R K (x.product R K y) := by
  let φ := Algebra.TensorProduct.lift (centerPoint R K x) (centerPoint R K y)
    (fun _ _ => Commute.all _ _)
  have hl : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeLeft : CenterRing (A := A) R K →ₐ[K]
        CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K).restrictScalars A) =
      (centerPoint R K x).restrictScalars A := by
    ext c
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
      map_one, mul_one, φ]
  have hr : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeRight : CenterRing (A := A) R K →ₐ[K]
        CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K).restrictScalars A) =
      (centerPoint R K y).restrictScalars A := by
    ext c
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, φ]
  rw [productCoordinates, scalarPoint_natural, map_mul, pointsMap_comp,
    pointsMap_comp, hl, hr, centerPoint_universal, centerPoint_universal,
    ← Lift.product_reduce R K x y]
  rfl

/-- Tensor coideal equation, derived from the defining evaluation quotient. -/
theorem productCoordinates_zero {r : FiberRing (A := A) R K} (hr : r ∈ ideal (A := A) R K) :
    productCoordinates (A := A) R K r = 0 := by
  apply centerTensor_separates R K
  intro x y
  exact (AlgHom.congr_fun (productCoordinates_evaluation R K x y) r).trans
    ((mem_ideal R K r).mp hr (x.product R K y))

/-- Comultiplication descends to the same full-family quotient. -/
def centerComultiplication : CenterRing (A := A) R K →ₐ[K]
    (CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K) :=
  Ideal.Quotient.liftₐ _ (productCoordinates (A := A) R K)
    (fun _ hr => productCoordinates_zero R K hr)

@[simp] theorem centerComultiplication_quotient :
    (centerComultiplication (A := A) R K).comp (quotient (A := A) R K) =
      productCoordinates (A := A) R K := by ext r; rfl

def inverseCoordinates : FiberRing (A := A) R K →ₐ[K] CenterRing (A := A) R K :=
  scalarPoint R K (universalPoint (A := A) R K)⁻¹

theorem inverseCoordinates_evaluation (x : Lift (A := A) R K) :
    (centerPoint R K x).comp (inverseCoordinates (A := A) R K) =
      evaluation R K (x.inverse R) := by
  rw [inverseCoordinates, scalarPoint_natural, map_inv,
    centerPoint_universal, ← Lift.inverse_reduce R K x]
  rfl

theorem inverseCoordinates_zero {r : FiberRing (A := A) R K} (hr : r ∈ ideal (A := A) R K) :
    inverseCoordinates (A := A) R K r = 0 := by
  apply centerPoint_separates R K
  intro x
  exact (AlgHom.congr_fun (inverseCoordinates_evaluation R K x) r).trans
    ((mem_ideal R K r).mp hr (x.inverse R))

def centerCoinverse : CenterRing (A := A) R K →ₐ[K] CenterRing (A := A) R K :=
  Ideal.Quotient.liftₐ _ (inverseCoordinates (A := A) R K)
    (fun _ hr => inverseCoordinates_zero R K hr)

@[simp] theorem centerCoinverse_quotient :
    (centerCoinverse (A := A) R K).comp (quotient (A := A) R K) =
      inverseCoordinates (A := A) R K := by ext r; rfl

/-- The identity belongs to the full family through the finite étale base algebra. -/
def centerCounit : CenterRing (A := A) R K →ₐ[K] K :=
  centerPoint R K (identityLift (A := A) R K)

@[simp] theorem centerCounit_quotient :
    (centerCounit (A := A) R K).comp (quotient (A := A) R K) =
      evaluation R K (identityLift (A := A) R K) := by ext r; rfl

omit [GrpObj (affine (A := A) R)] in
/-- Pure base ring coordinates detect equality of scalar affine points. -/
theorem scalarPoint_injective : Function.Injective (scalarPoint (A := A) (T := T) R K) := by
  intro x y h
  apply (coordinatesEquiv R).injective
  change coordinates R x = coordinates R y
  ext r
  have hr := AlgHom.congr_fun h (1 ⊗ₜ[A] r)
  simpa only [scalarPoint_tmul, map_one, one_mul] using hr

/-- The quotient universal point retains every scalar-extended coordinate. -/
theorem scalarPoint_universal :
    scalarPoint R K (universalPoint (A := A) R K) = quotient (A := A) R K := by
  ext r
  change scalarPoint R K (universalPoint R K) (1 ⊗ₜ[A] r) = quotient R K (1 ⊗ₜ[A] r)
  rw [scalarPoint_tmul, map_one, one_mul, universalPoint, coordinates_affineMap]
  rfl

/-- A center-algebra point determines a point of the affine group. -/
def pointOfCoordinates (f : CenterRing (A := A) R K →ₐ[K] T) :
    affine (A := A) T ⟶ affine (A := A) R :=
  pointsMap R (f.restrictScalars A) (universalPoint (A := A) R K)

/-- Naturality keeps the given scalar tower and literal quotient. -/
theorem pointOfCoordinates_natural (f : CenterRing (A := A) R K →ₐ[K] T) (φ : T →ₐ[K] U) :
    pointOfCoordinates R K (φ.comp f) = pointsMap R (φ.restrictScalars A)
      (pointOfCoordinates R K f) := by
  exact (pointsMap_comp R (f.restrictScalars A) (φ.restrictScalars A)
    (universalPoint (A := A) R K)).symm

theorem scalarPoint_pointOfCoordinates (f : CenterRing (A := A) R K →ₐ[K] T) :
    scalarPoint R K (pointOfCoordinates R K f) = f.comp (quotient (A := A) R K) := by
  rw [pointOfCoordinates, ← scalarPoint_natural, scalarPoint_universal]

/-- Descended counit gives the identity of the affine group. -/
theorem pointOfCoordinates_counit :
    pointOfCoordinates R K (centerCounit (A := A) R K) = 1 :=
  (centerPoint_universal R K (identityLift (A := A) R K)).trans (identityLift_reduce R K)

/-- Descended coinverse gives the inverse of the literal quotient universal point. -/
theorem pointOfCoordinates_coinverse :
    pointOfCoordinates R K (centerCoinverse (A := A) R K) = (universalPoint (A := A) R K)⁻¹ := by
  apply scalarPoint_injective R K
  rw [scalarPoint_pointOfCoordinates, centerCoinverse_quotient]
  rfl

/-- The universal product in the two quotient factors. -/
def universalProduct :
    affine (A := A) (CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K) ⟶ affine (A := A) R :=
  pointsMap R ((Algebra.TensorProduct.includeLeft : CenterRing (A := A) R K →ₐ[K]
    CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K).restrictScalars A)
      (universalPoint (A := A) R K) *
    pointsMap R (Algebra.TensorProduct.includeRight.restrictScalars A)
      (universalPoint (A := A) R K)

theorem pointOfCoordinates_comultiplication :
    pointOfCoordinates R K (centerComultiplication (A := A) R K) = universalProduct (A := A) R K := by
  apply scalarPoint_injective R K
  rw [scalarPoint_pointOfCoordinates, centerComultiplication_quotient]
  rfl

/-- Exact identity point law on every scalar algebra. -/
theorem pointOfCoordinates_one :
    pointOfCoordinates R K ((Algebra.ofId K T).comp (centerCounit (A := A) R K)) = 1 := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_counit]
  exact (pointsMap R ((Algebra.ofId K T).restrictScalars A)).map_one

/-- Exact inverse point law on every scalar algebra. -/
theorem pointOfCoordinates_inv (f : CenterRing (A := A) R K →ₐ[K] T) :
    pointOfCoordinates R K (f.comp (centerCoinverse (A := A) R K)) =
      (pointOfCoordinates R K f)⁻¹ := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_coinverse, map_inv]
  rfl

/-- Exact product point law on every scalar algebra. -/
theorem pointOfCoordinates_mul (f g : CenterRing (A := A) R K →ₐ[K] T) :
    pointOfCoordinates R K ((Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
      (centerComultiplication (A := A) R K)) =
      pointOfCoordinates R K f * pointOfCoordinates R K g := by
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hl : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeLeft : CenterRing (A := A) R K →ₐ[K]
        CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K).restrictScalars A) =
      f.restrictScalars A := by
    ext c
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
      map_one, mul_one, φ]
  have hr : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeRight : CenterRing (A := A) R K →ₐ[K]
        CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K).restrictScalars A) =
      g.restrictScalars A := by
    ext c
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, φ]
  rw [pointOfCoordinates_natural, pointOfCoordinates_comultiplication, universalProduct,
    map_mul, pointsMap_comp, pointsMap_comp, hl, hr]
  rfl

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory
local instance nextCenterBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The same next quotient has comultiplication from its proved coideal. -/
def nextCenterComultiplication :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    let C := AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K
    letI : CommRing C := Ideal.Quotient.commRing _
    letI : CommRing (C ⊗[K] C) := Algebra.TensorProduct.instCommRing
    C →ₐ[K] C ⊗[K] C := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.centerComultiplication (A := A) (Ring H F k K π) K

def nextCenterCoinverse :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    let C := AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K
    C →ₐ[K] C := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.centerCoinverse (A := A) (Ring H F k K π) K

def nextCenterCounit :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K →ₐ[K] K := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.centerCounit (A := A) (Ring H F k K π) K

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
