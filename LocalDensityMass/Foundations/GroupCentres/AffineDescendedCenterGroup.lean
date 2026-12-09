import LocalDensityMass.Foundations.GroupCentres.AffineEtaleCenterEffectiveDescent
import LocalDensityMass.Foundations.GroupCentres.AffineEtaleCenterGroup

/-! Coideal and group coordinates on affine-group geometric ideal
contractions. Faithful field extension reflects equations over all target algebras. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
local instance descendedBaseCommRing : CommRing (FiberRing (A := A) R k) := Algebra.TensorProduct.instCommRing
local instance descendedExtensionCommRing : CommRing (FiberRing (A := A) R K) := Algebra.TensorProduct.instCommRing
local instance descendedQuotientCommRing : CommRing (DescendedCenterRing (A := A) R k K) := Ideal.Quotient.commRing _
local instance descendedTensorCommRing : CommRing
    (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) := Algebra.TensorProduct.instCommRing
namespace Descended
local instance extensionTargetCommRing {T : Type u} [CommRing T] [Algebra k T] :
    CommRing (K ⊗[k] T) := Algebra.TensorProduct.instCommRing
variable {T U : Type u} [CommRing T] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
  [CommRing U] [Algebra A U] [Algebra k U] [IsScalarTower A k U]

omit [GrpObj (affine (A := A) R)] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- A typed scalar evaluation equation avoids inference through nested quotients. -/
theorem scalarPoint_includeRight (x : (affine (A := A) T ⟶ affine (A := A) R)) (r : R) :
    scalarPoint R k x (1 ⊗ₜ[A] r) = coordinates R x r := by
  rw [scalarPoint_tmul, map_one, one_mul]

/-- Literal equations for the contracted geometric ideal. -/
def Condition (x : (affine (A := A) T ⟶ affine (A := A) R)) : Prop :=
  ∀ r ∈ descendedIdeal (A := A) R k K, scalarPoint R k x r = 0

def extensionMap : T →ₐ[A] K ⊗[k] T :=
  (Algebra.TensorProduct.includeRight : T →ₐ[k] K ⊗[k] T).restrictScalars A

/-- Scalar extension of the affine group point. -/
def extendedPoint (x : (affine (A := A) T ⟶ affine (A := A) R)) : affine (A := A) (K ⊗[k] T) ⟶ affine (A := A) R :=
  AffineEtaleReduction.pointsMap R (extensionMap (A := A) k K) x

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Restricting extended evaluation keeps the literal coefficient inclusion. -/
theorem extendedEvaluation (x : (affine (A := A) T ⟶ affine (A := A) R)) :
    ((scalarPoint R K (extendedPoint (A := A) R k K x)).restrictScalars A).comp
      (residueFiberMap (A := A) R k K) =
    (Algebra.TensorProduct.includeRight.restrictScalars A).comp
      ((scalarPoint R k x).restrictScalars A) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b r =>
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, residueFiberMap,
      fiberMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, scalarPoint_tmul]
    have he : coordinates R (extendedPoint (A := A) R k K x) =
        (extensionMap (A := A) k K).comp (coordinates R x) :=
      coordinates_comp R (extensionMap (A := A) k K) x
    rw [he]
    change (algebraMap k K b ⊗ₜ[k] (1 : T)) * (1 ⊗ₜ[k] coordinates R x r) =
      1 ⊗ₜ[k] (algebraMap k T b * coordinates R x r)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := k) b (1 : K) (coordinates R x r))
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The exact geometric equations are equivalent after faithful field extension.
No flatness/nontriviality assumption on the target algebra is needed. -/
theorem condition_iff_extended (x : (affine (A := A) T ⟶ affine (A := A) R)) :
    Condition (A := A) R k K x ↔ CenterCondition (A := A) R K (extendedPoint (A := A) R k K x) := by
  constructor
  · intro hx
    have hh : (descendedIdeal (A := A) R k K).map (residueFiberMap (A := A) R k K).toRingHom ≤
        RingHom.ker (scalarPoint R K (extendedPoint (A := A) R k K x)).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change scalarPoint R K (extendedPoint (A := A) R k K x) (residueFiberMap (A := A) R k K r) = 0
      rw [show scalarPoint R K (extendedPoint (A := A) R k K x) (residueFiberMap (A := A) R k K r) =
        Algebra.TensorProduct.includeRight (scalarPoint R k x r) from
          AlgHom.congr_fun (extendedEvaluation R k K x) r, hx r hr, map_zero]
    rw [descendedIdeal_map] at hh
    exact hh
  · intro hx r hr
    have h := hx _ hr
    change scalarPoint R K (extendedPoint (A := A) R k K x) (residueFiberMap (A := A) R k K r) = 0 at h
    rw [show scalarPoint R K (extendedPoint (A := A) R k K x) (residueFiberMap (A := A) R k K r) =
        Algebra.TensorProduct.includeRight (scalarPoint R k x r) from
          AlgHom.congr_fun (extendedEvaluation R k K x) r] at h
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff k T (A := K) _).mp h

/-- Equations of the contraction define natural subgroups over every k-algebra. -/
def points : Subgroup ((affine (A := A) T ⟶ affine (A := A) R)) where
  carrier := {x | Condition (A := A) R k K x}
  one_mem' := by
    apply (condition_iff_extended R k K _).mpr
    change extendedPoint (A := A) R k K (1 : (affine (A := A) T ⟶ affine (A := A) R)) ∈ centerPoints (A := A) R K
    have he : extendedPoint (A := A) R k K (1 : (affine (A := A) T ⟶ affine (A := A) R)) = 1 :=
      (AffineEtaleReduction.pointsMap R (extensionMap (A := A) k K (T := T))).map_one
    rw [he]
    exact (centerPoints (A := A) R K).one_mem
  mul_mem' := by
    intro x y hx hy
    apply (condition_iff_extended R k K _).mpr
    change extendedPoint (A := A) R k K (x * y) ∈ centerPoints (A := A) R K
    rw [extendedPoint, map_mul]
    exact (centerPoints (A := A) R K).mul_mem
      ((condition_iff_extended R k K x).mp hx) ((condition_iff_extended R k K y).mp hy)
  inv_mem' := by
    intro x hx
    apply (condition_iff_extended R k K _).mpr
    change extendedPoint (A := A) R k K x⁻¹ ∈ centerPoints (A := A) R K
    have he : extendedPoint (A := A) R k K x⁻¹ = (extendedPoint (A := A) R k K x)⁻¹ :=
      (AffineEtaleReduction.pointsMap R (extensionMap (A := A) k K (T := T))).map_inv x
    rw [he]
    exact (centerPoints (A := A) R K).inv_mem ((condition_iff_extended R k K x).mp hx)

/-- Maps preserve the contracted equations. -/
theorem points_map (φ : T →ₐ[k] U) {x : (affine (A := A) T ⟶ affine (A := A) R)} (hx : x ∈ points (A := A) R k K) :
    AffineEtaleReduction.pointsMap R (φ.restrictScalars A) x ∈ points (A := A) R k K := by
  intro r hr
  rw [← scalarPoint_natural, AlgHom.comp_apply, hx r hr, map_zero]

/-- Literal affine-group quotient point over the residue base. -/
def universalPoint : affine (A := A) (DescendedCenterRing (A := A) R k K) ⟶ affine (A := A) R :=
  affineMap (((descendedQuotient (A := A) R k K).restrictScalars A).comp Algebra.TensorProduct.includeRight)

def pointOfCoordinates (f : DescendedCenterRing (A := A) R k K →ₐ[k] T) : (affine (A := A) T ⟶ affine (A := A) R) :=
  AffineEtaleReduction.pointsMap R (f.restrictScalars A) (universalPoint (A := A) R k K)

omit [Fintype k] [Algebra.IsAlgebraic k K] in
theorem scalarPoint_universal :
    scalarPoint R k (universalPoint (A := A) R k K) = descendedQuotient (A := A) R k K := by
  ext r
  change scalarPoint R k (universalPoint (A := A) R k K) (1 ⊗ₜ[A] r) = descendedQuotient (A := A) R k K (1 ⊗ₜ[A] r)
  rw [scalarPoint_tmul, map_one, one_mul, universalPoint, coordinates_affineMap]
  rfl


omit [Fintype k] [Algebra.IsAlgebraic k K] in
theorem scalarPoint_pointOfCoordinates (f : DescendedCenterRing (A := A) R k K →ₐ[k] T) :
    scalarPoint R k (pointOfCoordinates (A := A) R k K f) = f.comp (descendedQuotient (A := A) R k K) := by
  rw [pointOfCoordinates, ← scalarPoint_natural, scalarPoint_universal]

omit [Fintype k] [Algebra.IsAlgebraic k K] in
theorem pointOfCoordinates_condition (f : DescendedCenterRing (A := A) R k K →ₐ[k] T) :
    Condition (A := A) R k K (pointOfCoordinates (A := A) R k K f) := by
  intro r hr
  rw [scalarPoint_pointOfCoordinates, AlgHom.comp_apply]
  change f (Ideal.Quotient.mk _ r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Exact natural quotient representation, with the derived subgroup law. -/
def algebraPointsEquiv : (DescendedCenterRing (A := A) R k K →ₐ[k] T) ≃ points (A := A) R k K (T := T) where
  toFun f := ⟨pointOfCoordinates (A := A) R k K f, pointOfCoordinates_condition R k K f⟩
  invFun x := Ideal.Quotient.liftₐ _ (scalarPoint R k x.val) x.property
  left_inv f := by
    apply AlgHom.ext
    intro c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    change scalarPoint R k (pointOfCoordinates (A := A) R k K f) r = _
    rw [scalarPoint_pointOfCoordinates]
    rfl
  right_inv x := by
    apply Subtype.ext
    apply scalarPoint_injective (A := A) R k
    rw [scalarPoint_pointOfCoordinates]
    ext r
    rfl

/-- The universal contracted quotient point satisfies its equations. -/
theorem universalPoint_mem : universalPoint (A := A) R k K ∈ points (A := A) R k K := by
  intro r hr
  rw [scalarPoint_universal]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

/-- Literal product of the two contracted universal points. -/
def universalProduct : affine (A := A) (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) ⟶ affine (A := A) R :=
  AffineEtaleReduction.pointsMap R ((Algebra.TensorProduct.includeLeft : DescendedCenterRing (A := A) R k K →ₐ[k]
    (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K)).restrictScalars A)
      (universalPoint (A := A) R k K) *
  AffineEtaleReduction.pointsMap R (Algebra.TensorProduct.includeRight.restrictScalars A) (universalPoint (A := A) R k K)

/-- Genuine residue-base coideal equation, derived by faithful extension. -/
theorem productCoordinates_zero {r : FiberRing (A := A) R k} (hr : r ∈ descendedIdeal (A := A) R k K) :
    scalarPoint R k (universalProduct (A := A) R k K) r = 0 := by
  letI : CommRing (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) :=
    Algebra.TensorProduct.instCommRing
  let left : DescendedCenterRing (A := A) R k K →ₐ[k]
      (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) :=
    Algebra.TensorProduct.includeLeft
  let right : DescendedCenterRing (A := A) R k K →ₐ[k]
      (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) :=
    Algebra.TensorProduct.includeRight
  have hx := points_map R k K left (universalPoint_mem R k K)
  have hy := points_map R k K right (universalPoint_mem R k K)
  have hm : universalProduct (A := A) R k K ∈ points (A := A) R k K :=
    (points (A := A) R k K).mul_mem hx hy
  exact hm r hr

/-- Residue-base comultiplication on the contracted quotient. -/
def comultiplication : DescendedCenterRing (A := A) R k K →ₐ[k]
    (DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K) :=
  Ideal.Quotient.liftₐ _ (scalarPoint R k (universalProduct (A := A) R k K))
    (fun _ hr => productCoordinates_zero R k K hr)

/-- Residue-base inverse coordinates on the contracted quotient. -/
def coinverse : DescendedCenterRing (A := A) R k K →ₐ[k] DescendedCenterRing (A := A) R k K :=
  Ideal.Quotient.liftₐ _ (scalarPoint R k (universalPoint (A := A) R k K)⁻¹)
    ((points (A := A) R k K).inv_mem (universalPoint_mem R k K))

/-- The counit is the literal affine-group identity evaluation in k. -/
def counit : DescendedCenterRing (A := A) R k K →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (scalarPoint R k (1 : (affine (A := A) k ⟶ affine (A := A) R))) (points (A := A) R k K).one_mem

theorem pointOfCoordinates_counit : pointOfCoordinates (A := A) R k K (counit (A := A) R k K) = 1 := by
  apply scalarPoint_injective (A := A) R k
  rw [scalarPoint_pointOfCoordinates]
  ext r
  rfl

theorem pointOfCoordinates_coinverse :
    pointOfCoordinates (A := A) R k K (coinverse (A := A) R k K) = (universalPoint (A := A) R k K)⁻¹ := by
  apply scalarPoint_injective (A := A) R k
  rw [scalarPoint_pointOfCoordinates]
  ext r
  rfl

theorem pointOfCoordinates_comultiplication :
    pointOfCoordinates (A := A) R k K (comultiplication (A := A) R k K) = universalProduct (A := A) R k K := by
  apply scalarPoint_injective (A := A) R k
  rw [scalarPoint_pointOfCoordinates]
  ext r
  rfl

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The quotient representation preserves every scalar-algebra map. -/
theorem pointOfCoordinates_natural (f : DescendedCenterRing (A := A) R k K →ₐ[k] T) (φ : T →ₐ[k] U) :
    pointOfCoordinates (A := A) R k K (φ.comp f) = AffineEtaleReduction.pointsMap R (φ.restrictScalars A)
      (pointOfCoordinates (A := A) R k K f) := by
  exact (pointsMap_comp R (f.restrictScalars A) (φ.restrictScalars A)
    (universalPoint (A := A) R k K)).symm

theorem pointOfCoordinates_one :
    pointOfCoordinates (A := A) R k K ((Algebra.ofId k T).comp (counit (A := A) R k K)) = 1 := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_counit]
  exact (AffineEtaleReduction.pointsMap R ((Algebra.ofId k T).restrictScalars A)).map_one

theorem pointOfCoordinates_inv (f : DescendedCenterRing (A := A) R k K →ₐ[k] T) :
    pointOfCoordinates (A := A) R k K (f.comp (coinverse (A := A) R k K)) =
      (pointOfCoordinates (A := A) R k K f)⁻¹ := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_coinverse, map_inv]
  rfl

theorem pointOfCoordinates_mul (f g : DescendedCenterRing (A := A) R k K →ₐ[k] T) :
    pointOfCoordinates (A := A) R k K ((Algebra.TensorProduct.lift f g
      (fun _ _ => Commute.all _ _)).comp (comultiplication (A := A) R k K)) =
      pointOfCoordinates (A := A) R k K f * pointOfCoordinates (A := A) R k K g := by
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hl : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeLeft : DescendedCenterRing (A := A) R k K →ₐ[k]
        DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K).restrictScalars A) =
      f.restrictScalars A := by
    ext c
    simp only [φ, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hr : (φ.restrictScalars A).comp
      ((Algebra.TensorProduct.includeRight : DescendedCenterRing (A := A) R k K →ₐ[k]
        DescendedCenterRing (A := A) R k K ⊗[k] DescendedCenterRing (A := A) R k K).restrictScalars A) =
      g.restrictScalars A := by
    ext c
    simp only [φ, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rw [pointOfCoordinates_natural, pointOfCoordinates_comultiplication, universalProduct,
    map_mul, pointsMap_comp, pointsMap_comp, hl, hr]
  rfl


def pointsMap (φ : T →ₐ[k] U) : points (A := A) R k K (T := T) →* points (A := A) R k K (T := U) where
  toFun x := ⟨AffineEtaleReduction.pointsMap R (φ.restrictScalars A) x.val, points_map R k K φ x.property⟩
  map_one' := Subtype.ext ((AffineEtaleReduction.pointsMap R (φ.restrictScalars A)).map_one)
  map_mul' x y := Subtype.ext ((AffineEtaleReduction.pointsMap R (φ.restrictScalars A)).map_mul x.val y.val)



namespace CenterGroup
open NaiveOrthogonal
local instance (priority := 50) globalAlgebraA (X : Over (Base (A := k))) :
    Algebra A (globalRing X) := FlatGroup.LiftableReduction.ResidueGroup.globalAlgebraA X
local instance globalTower (X : Over (Base (A := k))) : IsScalarTower A k (globalRing X) :=
  FlatGroup.LiftableReduction.ResidueGroup.globalTower X

/-- Spec of the same full-family quotient over k. -/
def centerObject : Over (Base (A := k)) := affine (A := k) (DescendedCenterRing (A := A) R k K)

/-- Natural subgroup points on all schemes, using their global sections. -/
def pointPresheaf : (Over (Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (points (A := A) R k K (T := globalRing X.unop))
  map f := GrpCat.ofHom (Descended.pointsMap (A := A) R k K (globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R _
    rw [coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply (coordinatesEquiv R).injective
    change coordinates R (affineMap _ ≫ _) = coordinates R (affineMap _ ≫ affineMap _ ≫ _)
    rw [coordinates_comp, coordinates_comp, coordinates_comp]
    ext c
    simp [globalPullback] <;> rfl

/-- Gamma-Spec and literal quotient coordinates represent every scheme point. -/
def schemeRepresented :
    (pointPresheaf (A := A) R k K ⋙ forget GrpCat).RepresentableBy (centerObject (A := A) R k K) := by
  refine { homEquiv := fun {X} =>
    ((affineOverHomEquiv (A := k) (DescendedCenterRing (A := A) R k K) X).trans
      (algebraPointsEquiv (A := A) R k K)), homEquiv_comp := ?_ }
  intro X Y f g
  apply Subtype.ext
  change pointOfCoordinates (A := A) R k K (affineOverHomEquiv (A := k) (DescendedCenterRing (A := A) R k K) X (f ≫ g)) = _
  exact (congrArg (fun φ : DescendedCenterRing (A := A) R k K →ₐ[k] globalRing X =>
    pointOfCoordinates (A := A) R k K φ)
      (affineOverHomEquiv_comp (A := k) (DescendedCenterRing (A := A) R k K) f g)).trans
    (pointOfCoordinates_natural R k K
      (affineOverHomEquiv (A := k) (DescendedCenterRing (A := A) R k K) Y g) (globalPullback f))

/-- Every categorical group diagram is derived on the contracted center. -/
def groupObject : GrpObj (centerObject (A := A) R k K) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (A := A) R k K) (schemeRepresented (A := A) R k K)

/-- Exact multiplication law on unrestricted scheme points. -/
def schemePointsMulEquiv (X : Over (Base (A := k))) :
    letI := groupObject (A := A) R k K
    (X ⟶ centerObject (A := A) R k K) ≃* points (A := A) R k K (T := globalRing X) := by
  letI := groupObject (A := A) R k K
  exact { toEquiv := (schemeRepresented (A := A) R k K).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (A := A) R k K)
            (schemeRepresented (A := A) R k K)).hom.app (op X)).hom.map_mul }


/-- Quotient coordinate morphism into the affine group scheme. -/
def centerMorphism : (centerObject (A := A) R k K).left ⟶ (affine (A := A) R).left :=
  (universalPoint (A := A) R k K).left

omit [Fintype k] [Algebra.IsAlgebraic k K] in
theorem projection_comp : (centerObject (A := A) R k K).hom ≫
    FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k) =
      centerMorphism (A := A) R k K ≫ (affine (A := A) R).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap k (DescendedCenterRing (A := A) R k K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A k)) = _
  rw [centerMorphism, universalPoint]
  change _ = Spec.map (CommRingCat.ofHom _ ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact ((((descendedQuotient (A := A) R k K).restrictScalars A).comp
    Algebra.TensorProduct.includeRight).commutes a).symm

/-- The comparison uses the literal categorical pullback. -/
def comparison : centerObject (A := A) R k K ⟶ GeometricGroup.fiberObject (A := A) R k :=
  Over.homMk (Limits.pullback.lift (centerMorphism (A := A) R k K)
    (centerObject (A := A) R k K).hom (projection_comp (A := A) R k K).symm)
      (by simp [GeometricGroup.fiberObject, Over.pullback])

/-- Exact comparison of unrestricted scheme points is subgroup inclusion. -/
theorem comparison_points (X : Over (Base (A := k))) (g : X ⟶ centerObject (A := A) R k K) :
    GeometricGroup.fiberPointsMulEquiv (A := A) R k X (g ≫ comparison (A := A) R k K) =
      (schemePointsMulEquiv (A := A) R k K X g).val := by
  apply (coordinatesEquiv R).injective
  let φ := affineOverHomEquiv (A := k) (DescendedCenterRing (A := A) R k K) X g
  let q : R →ₐ[A] DescendedCenterRing (A := A) R k K :=
    ((descendedQuotient (A := A) R k K).restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hr : coordinates R (pointOfCoordinates (A := A) R k K φ) = (φ.restrictScalars A).comp q :=
    (coordinates_comp R (φ.restrictScalars A) (universalPoint (A := A) R k K)).trans
      (congrArg (fun z => (φ.restrictScalars A).comp z) (coordinates_affineMap R q))
  refine (coordinates_affineMap R _).trans (?_ : _ = _)
  refine Eq.trans ?_ hr.symm
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.left (CommRingCat.of R)
      ((((Over.mapPullbackAdj (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism
        (A := A) (K := k))).homEquiv X (affine (A := A) R)).symm
          (g ≫ comparison (A := A) R k K)).left)).hom r =
    (globalHomEquiv X.left (CommRingCat.of (DescendedCenterRing (A := A) R k K)) g.left).hom (q r)
  have he := congrArg (fun f : X.left ⟶ (affine (A := A) R).left =>
    (globalHomEquiv X.left (CommRingCat.of R) f).hom r)
      (GeometricGroup.fiberAdjunction_left (A := A) R k X (g ≫ comparison (A := A) R k K))
  have hc : (g ≫ comparison (A := A) R k K).left ≫
      Limits.pullback.fst (affine (A := A) R).hom
        (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k)) =
      g.left ≫ centerMorphism (A := A) R k K := by
    change (g.left ≫ Limits.pullback.lift (centerMorphism (A := A) R k K)
      (centerObject (A := A) R k K).hom (projection_comp (A := A) R k K).symm) ≫
        Limits.pullback.fst (affine (A := A) R).hom
          (FlatGroup.LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k)) = _
    exact (Category.assoc g.left _ _).trans
      (congrArg (fun z => g.left ≫ z) (Limits.pullback.lift_fst
        (centerMorphism (A := A) R k K) (centerObject (A := A) R k K).hom
          (projection_comp (A := A) R k K).symm))
  refine he.trans ((congrArg (fun f : X.left ⟶ (affine (A := A) R).left =>
    (globalHomEquiv X.left (CommRingCat.of R) f).hom r) hc).trans ?_)
  exact congrArg (fun f : CommRingCat.of R ⟶ globalRing X => f r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of R)
      (CommRingCat.of (DescendedCenterRing (A := A) R k K)) g.left (CommRingCat.ofHom q.toRingHom))

/-- The comparison acts by group homomorphisms on every scheme. -/
def comparisonPointsHom (X : Over (Base (A := k))) :
    letI := groupObject (A := A) R k K
    letI := GeometricGroup.fiberGroupObject (A := A) R k
    (X ⟶ centerObject (A := A) R k K) →* (X ⟶ GeometricGroup.fiberObject (A := A) R k) := by
  letI := groupObject (A := A) R k K
  letI := GeometricGroup.fiberGroupObject (A := A) R k
  exact (GeometricGroup.fiberPointsMulEquiv (A := A) R k X).symm.toMonoidHom.comp
    ((points (A := A) R k K).subtype.comp (schemePointsMulEquiv (A := A) R k K X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := k)))
    (g : X ⟶ centerObject (A := A) R k K) :
    comparisonPointsHom (A := A) R k K X g = g ≫ comparison (A := A) R k K := by
  letI := groupObject (A := A) R k K
  letI := GeometricGroup.fiberGroupObject (A := A) R k
  apply (GeometricGroup.fiberPointsMulEquiv (A := A) R k X).injective
  change (GeometricGroup.fiberPointsMulEquiv (A := A) R k X)
    ((GeometricGroup.fiberPointsMulEquiv (A := A) R k X).symm ((schemePointsMulEquiv (A := A) R k K X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (comparison_points (A := A) R k K X g).symm

open CartesianMonoidalCategory MonoidalCategory

/-- Literal identity and multiplication comparison diagrams commute. -/
theorem comparison_isMonHom :
    letI := groupObject (A := A) R k K
    letI := GeometricGroup.fiberGroupObject (A := A) R k
    IsMonHom (comparison (A := A) R k K) := by
  letI := groupObject (A := A) R k K
  letI := GeometricGroup.fiberGroupObject (A := A) R k
  constructor
  · have h := (comparisonPointsHom (A := A) R k K (𝟙_ (Over (Base (A := k))))).map_one
    simpa only [comparisonPointsHom_eq, Hom.one_def, toUnit_unit, Category.id_comp] using h
  · have h := (comparisonPointsHom (A := A) R k K
      (centerObject (A := A) R k K ⊗ centerObject (A := A) R k K)).map_mul (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The inclusion is Mono over Spec k. -/
theorem comparison_mono : Mono (comparison (A := A) R k K) := by
  letI := groupObject (A := A) R k K
  constructor
  intro X f g h
  apply (schemePointsMulEquiv (A := A) R k K X).injective
  apply Subtype.ext
  rw [← comparison_points (A := A) R k K X f, ← comparison_points (A := A) R k K X g, h]

theorem comparison_inv :
    letI := groupObject (A := A) R k K
    letI := GeometricGroup.fiberGroupObject (A := A) R k
    GrpObj.inv ≫ comparison (A := A) R k K = comparison (A := A) R k K ≫ GrpObj.inv := by
  letI := groupObject (A := A) R k K
  letI := GeometricGroup.fiberGroupObject (A := A) R k
  letI := comparison_isMonHom (A := A) R k K
  exact GrpObj.inv_hom (comparison (A := A) R k K)

end CenterGroup

end Descended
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
local instance nextDescendedBaseCommRing : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _

/-- The first step supplies a group on its same next contracted center. -/
def nextDescendedCenterGroupObject :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    GrpObj (AffineEtaleReduction.Descended.CenterGroup.centerObject (A := A) (Ring H F k K π) k K) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
    groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.Descended.CenterGroup.groupObject (A := A) (Ring H F k K π) k K

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Residue data derive the next contracted-center group, with no stage certificate. -/
def geometricNextDescendedCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
      Ideal.Quotient.commRing _
    letI : GrpObj (AffineEtaleReduction.affine (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
        L.geometricFullCenterDilatationGroup D
    letI := Over.cartesianMonoidalCategory (Spec (.of κ))
    GrpObj (AffineEtaleReduction.Descended.CenterGroup.centerObject (A := A)
      (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (AffineEtaleReduction.affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  letI := Over.cartesianMonoidalCategory (Spec (.of κ))
  exact AffineEtaleReduction.Descended.CenterGroup.groupObject (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) κ (AlgebraicClosure κ)
end LocalDensityMass.BasedLattice
