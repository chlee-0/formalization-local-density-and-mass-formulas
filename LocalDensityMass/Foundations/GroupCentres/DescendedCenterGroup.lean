import LocalDensityMass.Foundations.GroupCentres.EtaleCenterEffectiveDescent
import LocalDensityMass.Foundations.GroupCentres.EtaleCenterGroup

/-! Group coordinates on the geometric ideal's residue contraction.
Faithful scalar extension reflects equations; residue-valued points are not
assumed to detect the geometric ideal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
local instance descendedBaseCommRing : CommRing (FiberRing H F k) := Algebra.TensorProduct.instCommRing
local instance descendedExtensionCommRing : CommRing (FiberRing H F K) := Algebra.TensorProduct.instCommRing
local instance descendedQuotientCommRing : CommRing (DescendedCenterRing H F k K) := Ideal.Quotient.commRing _

local instance descendedTensorCommRing : CommRing
    (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) := Algebra.TensorProduct.instCommRing

namespace Descended
local instance extensionTargetCommRing {T : Type*} [CommRing T] [Algebra k T] :
    CommRing (K ⊗[k] T) := Algebra.TensorProduct.instCommRing
variable {T U : Type*} [CommRing T] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
  [CommRing U] [Algebra A U] [Algebra k U] [IsScalarTower A k U]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- A typed scalar evaluation equation avoids inference through nested quotients. -/
theorem scalarPoint_includeRight (x : Point H F T) (r : CoordinateRing H F) :
    scalarPoint H F k x (1 ⊗ₜ[A] r) = x.coordinates r := by
  rw [scalarPoint_tmul, map_one, one_mul]

/-- Literal equations for the contracted geometric ideal. -/
def Condition (x : Point H F T) : Prop :=
  ∀ r ∈ descendedIdeal H F k K, scalarPoint H F k x r = 0

def extensionMap : T →ₐ[A] K ⊗[k] T :=
  (Algebra.TensorProduct.includeRight : T →ₐ[k] K ⊗[k] T).restrictScalars A

/-- Scalar extension of the h point. -/
def extendedPoint (x : Point H F T) : Point H F (K ⊗[k] T) :=
  Point.map H F (extensionMap (A := A) k K) x

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Restricting extended evaluation keeps the literal coefficient inclusion. -/
theorem extendedEvaluation (x : Point H F T) :
    ((scalarPoint H F K (extendedPoint H F k K x)).restrictScalars A).comp
      (residueFiberMap H F k K) =
    (Algebra.TensorProduct.includeRight.restrictScalars A).comp
      ((scalarPoint H F k x).restrictScalars A) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b r =>
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, residueFiberMap,
      fiberMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, scalarPoint_tmul]
    change (algebraMap k K b ⊗ₜ[k] (1 : T)) * (1 ⊗ₜ[k] x.coordinates r) =
      1 ⊗ₜ[k] (algebraMap k T b * x.coordinates r)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := k) b (1 : K) (x.coordinates r))
  | add z w hz hw => simp only [map_add, hz, hw]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The exact geometric equations are equivalent after faithful field extension.
No flatness/nontriviality assumption on the target algebra is needed. -/
theorem condition_iff_extended (x : Point H F T) :
    Condition H F k K x ↔ CenterCondition H F K (extendedPoint H F k K x) := by
  constructor
  · intro hx
    have hh : (descendedIdeal H F k K).map (residueFiberMap H F k K).toRingHom ≤
        RingHom.ker (scalarPoint H F K (extendedPoint H F k K x)).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change scalarPoint H F K (extendedPoint H F k K x) (residueFiberMap H F k K r) = 0
      rw [show scalarPoint H F K (extendedPoint H F k K x) (residueFiberMap H F k K r) =
        Algebra.TensorProduct.includeRight (scalarPoint H F k x r) from
          AlgHom.congr_fun (extendedEvaluation H F k K x) r, hx r hr, map_zero]
    rw [descendedIdeal_map] at hh
    exact hh
  · intro hx r hr
    have h := hx _ hr
    change scalarPoint H F K (extendedPoint H F k K x) (residueFiberMap H F k K r) = 0 at h
    rw [show scalarPoint H F K (extendedPoint H F k K x) (residueFiberMap H F k K r) =
        Algebra.TensorProduct.includeRight (scalarPoint H F k x r) from
          AlgHom.congr_fun (extendedEvaluation H F k K x) r] at h
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff k T (A := K) _).mp h

/-- Equations of the contraction define natural subgroups over every k-algebra. -/
def points : Subgroup (Point H F T) where
  carrier := {x | Condition H F k K x}
  one_mem' := by
    apply (condition_iff_extended H F k K _).mpr
    change extendedPoint H F k K (1 : Point H F T) ∈ centerPoints H F K
    have he : extendedPoint H F k K (1 : Point H F T) = 1 :=
      (Point.mapHom H F (extensionMap (A := A) k K (T := T))).map_one
    rw [he]
    exact (centerPoints H F K).one_mem
  mul_mem' := by
    intro x y hx hy
    apply (condition_iff_extended H F k K _).mpr
    change extendedPoint H F k K (x * y) ∈ centerPoints H F K
    rw [extendedPoint, point_map_mul]
    exact (centerPoints H F K).mul_mem
      ((condition_iff_extended H F k K x).mp hx) ((condition_iff_extended H F k K y).mp hy)
  inv_mem' := by
    intro x hx
    apply (condition_iff_extended H F k K _).mpr
    change extendedPoint H F k K x⁻¹ ∈ centerPoints H F K
    have he : extendedPoint H F k K x⁻¹ = (extendedPoint H F k K x)⁻¹ :=
      (Point.mapHom H F (extensionMap (A := A) k K (T := T))).map_inv x
    rw [he]
    exact (centerPoints H F K).inv_mem ((condition_iff_extended H F k K x).mp hx)

/-- Maps preserve the contracted equations. -/
theorem points_map (φ : T →ₐ[k] U) {x : Point H F T} (hx : x ∈ points H F k K) :
    Point.map H F (φ.restrictScalars A) x ∈ points H F k K := by
  intro r hr
  rw [← scalarPoint_natural, AlgHom.comp_apply, hx r hr, map_zero]

/-- H quotient point over the residue base. -/
def universalPoint : Point H F (DescendedCenterRing H F k K) :=
  ⟨((descendedQuotient H F k K).restrictScalars A).comp Algebra.TensorProduct.includeRight⟩

def pointOfCoordinates (f : DescendedCenterRing H F k K →ₐ[k] T) : Point H F T :=
  Point.map H F (f.restrictScalars A) (universalPoint H F k K)

omit [Fintype k] [Algebra.IsAlgebraic k K] [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem scalarPoint_universal :
    scalarPoint H F k (universalPoint H F k K) = descendedQuotient H F k K := by
  ext r
  change algebraMap k _ 1 * descendedQuotient H F k K (1 ⊗ₜ[A] r) = _
  rw [map_one, one_mul]
  rfl

omit [Fintype k] [Algebra.IsAlgebraic k K] [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem scalarPoint_pointOfCoordinates (f : DescendedCenterRing H F k K →ₐ[k] T) :
    scalarPoint H F k (pointOfCoordinates H F k K f) = f.comp (descendedQuotient H F k K) := by
  rw [pointOfCoordinates, ← scalarPoint_natural, scalarPoint_universal]

omit [Fintype k] [Algebra.IsAlgebraic k K] [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem pointOfCoordinates_condition (f : DescendedCenterRing H F k K →ₐ[k] T) :
    Condition H F k K (pointOfCoordinates H F k K f) := by
  intro r hr
  rw [scalarPoint_pointOfCoordinates, AlgHom.comp_apply]
  change f (Ideal.Quotient.mk _ r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Exact natural quotient representation, with the derived subgroup law. -/
def algebraPointsEquiv : (DescendedCenterRing H F k K →ₐ[k] T) ≃ points H F k K (T := T) where
  toFun f := ⟨pointOfCoordinates H F k K f, pointOfCoordinates_condition H F k K f⟩
  invFun x := Ideal.Quotient.liftₐ _ (scalarPoint H F k x.val) x.property
  left_inv f := by
    apply AlgHom.ext
    intro c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    change scalarPoint H F k (pointOfCoordinates H F k K f) r = _
    rw [scalarPoint_pointOfCoordinates]
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Point.ext H F
    ext r
    change scalarPoint H F k x.val (1 ⊗ₜ[A] r) = x.val.coordinates r
    rw [scalarPoint_tmul, map_one, one_mul]

/-- The universal contracted quotient point satisfies its equations. -/
theorem universalPoint_mem : universalPoint H F k K ∈ points H F k K := by
  intro r hr
  rw [scalarPoint_universal]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

/-- Literal product of the two contracted universal points. -/
def universalProduct : Point H F
    (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
  Point.map H F ((Algebra.TensorProduct.includeLeft : DescendedCenterRing H F k K →ₐ[k]
    (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K)).restrictScalars A)
      (universalPoint H F k K) *
  Point.map H F (Algebra.TensorProduct.includeRight.restrictScalars A) (universalPoint H F k K)

/-- Genuine residue-base coideal equation, derived by faithful extension. -/
theorem productCoordinates_zero {r : FiberRing H F k} (hr : r ∈ descendedIdeal H F k K) :
    scalarPoint H F k (universalProduct H F k K) r = 0 := by
  letI : CommRing (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
    Algebra.TensorProduct.instCommRing
  let left : DescendedCenterRing H F k K →ₐ[k]
      (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
    Algebra.TensorProduct.includeLeft
  let right : DescendedCenterRing H F k K →ₐ[k]
      (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
    Algebra.TensorProduct.includeRight
  have hx := points_map H F k K left (universalPoint_mem H F k K)
  have hy := points_map H F k K right (universalPoint_mem H F k K)
  have hm : universalProduct H F k K ∈ points H F k K :=
    (points H F k K).mul_mem hx hy
  exact hm r hr

/-- Residue-base comultiplication on the contracted quotient. -/
def comultiplication : DescendedCenterRing H F k K →ₐ[k]
    (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
  Ideal.Quotient.liftₐ _ (scalarPoint H F k (universalProduct H F k K))
    (fun _ hr => productCoordinates_zero H F k K hr)

/-- Residue-base inverse coordinates on the contracted quotient. -/
def coinverse : DescendedCenterRing H F k K →ₐ[k] DescendedCenterRing H F k K :=
  Ideal.Quotient.liftₐ _ (scalarPoint H F k (universalPoint H F k K)⁻¹)
    ((points H F k K).inv_mem (universalPoint_mem H F k K))

/-- The counit is the h identity evaluation in k. -/
def counit : DescendedCenterRing H F k K →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (scalarPoint H F k (1 : Point H F k)) (points H F k K).one_mem

theorem pointOfCoordinates_counit : pointOfCoordinates H F k K (counit H F k K) = 1 := by
  apply Point.ext H F
  ext r
  change scalarPoint H F k (1 : Point H F k) (1 ⊗ₜ[A] r) = _
  rw [scalarPoint_tmul, map_one, one_mul]

theorem pointOfCoordinates_coinverse :
    pointOfCoordinates H F k K (coinverse H F k K) = (universalPoint H F k K)⁻¹ := by
  apply Point.ext H F
  ext r
  change scalarPoint H F k (universalPoint H F k K)⁻¹ (1 ⊗ₜ[A] r) = _
  rw [scalarPoint_tmul, map_one, one_mul]

theorem pointOfCoordinates_comultiplication :
    pointOfCoordinates H F k K (comultiplication H F k K) = universalProduct H F k K := by
  letI : CommRing (DescendedCenterRing H F k K ⊗[k] DescendedCenterRing H F k K) :=
    Algebra.TensorProduct.instCommRing
  apply Point.ext H F
  ext r
  change scalarPoint H F k (universalProduct H F k K) (1 ⊗ₜ[A] r) = _
  exact scalarPoint_includeRight H F k _ r

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The quotient representation preserves every scalar-algebra map. -/
theorem pointOfCoordinates_natural (f : DescendedCenterRing H F k K →ₐ[k] T) (φ : T →ₐ[k] U) :
    pointOfCoordinates H F k K (φ.comp f) = Point.map H F (φ.restrictScalars A)
      (pointOfCoordinates H F k K f) := by
  apply Point.ext H F
  rfl

theorem pointOfCoordinates_one :
    pointOfCoordinates H F k K ((Algebra.ofId k T).comp (counit H F k K)) = 1 := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_counit]
  exact (Point.mapHom H F ((Algebra.ofId k T).restrictScalars A)).map_one

theorem pointOfCoordinates_inv (f : DescendedCenterRing H F k K →ₐ[k] T) :
    pointOfCoordinates H F k K (f.comp (coinverse H F k K)) =
      (pointOfCoordinates H F k K f)⁻¹ := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_coinverse, point_map_inv]
  rfl

theorem pointOfCoordinates_mul (f g : DescendedCenterRing H F k K →ₐ[k] T) :
    pointOfCoordinates H F k K ((Algebra.TensorProduct.lift f g
      (fun _ _ => Commute.all _ _)).comp (comultiplication H F k K)) =
      pointOfCoordinates H F k K f * pointOfCoordinates H F k K g := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_comultiplication, universalProduct, point_map_mul]
  congr 1
  · apply Point.ext H F
    ext r
    simp only [pointOfCoordinates, Point.map, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · apply Point.ext H F
    ext r
    simp only [pointOfCoordinates, Point.map, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]


def pointsMap (φ : T →ₐ[k] U) : points H F k K (T := T) →* points H F k K (T := U) where
  toFun x := ⟨Point.map H F (φ.restrictScalars A) x.val, points_map H F k K φ x.property⟩
  map_one' := Subtype.ext ((Point.mapHom H F (φ.restrictScalars A)).map_one)
  map_mul' x y := Subtype.ext ((Point.mapHom H F (φ.restrictScalars A)).map_mul x.val y.val)


namespace CenterGroup

local instance (priority := 50) globalAlgebraA (X : Over (Base (A := k))) :
    Algebra A (globalRing X) := LiftableReduction.ResidueGroup.globalAlgebraA X
local instance globalTower (X : Over (Base (A := k))) : IsScalarTower A k (globalRing X) :=
  LiftableReduction.ResidueGroup.globalTower X

/-- The same contracted geometric quotient, as an affine scheme. -/
def centerScheme : Scheme := Spec (.of (DescendedCenterRing H F k K))

def projection : centerScheme H F k K ⟶ Base (A := k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (DescendedCenterRing H F k K)))

def centerMorphism : centerScheme H F k K ⟶ flatClosureScheme H F :=
  Spec.map (CommRingCat.ofHom (universalPoint H F k K).coordinates.toRingHom)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The coordinate comparison has its scalar base equation. -/
theorem projection_comp : projection H F k K ≫ LiftableReduction.ResidueGroup.scalarMorphism (A := A) =
    centerMorphism H F k K ≫ flatClosureProjection H F := by
  let f : CommRingCat.of A ⟶ CommRingCat.of k := CommRingCat.ofHom (algebraMap A k)
  let g : CommRingCat.of k ⟶ CommRingCat.of (DescendedCenterRing H F k K) :=
    CommRingCat.ofHom (algebraMap k (DescendedCenterRing H F k K))
  let b : CommRingCat.of A ⟶ CommRingCat.of (CoordinateRing H F) :=
    CommRingCat.ofHom (algebraMap A (CoordinateRing H F))
  let q : CommRingCat.of (CoordinateRing H F) ⟶ CommRingCat.of (DescendedCenterRing H F k K) :=
    CommRingCat.ofHom (universalPoint H F k K).coordinates.toRingHom
  have he : f ≫ g = b ≫ q := by
    ext a
    exact ((universalPoint H F k K).coordinates.commutes a).symm
  exact (Spec.map_comp f g).symm.trans
    ((congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (DescendedCenterRing H F k K) =>
      Spec.map h) he).trans (Spec.map_comp b q))

attribute [local instance] Over.cartesianMonoidalCategory
/-- All residue-field schemes, with the global-section scalar maps. -/
def pointPresheaf : (Over (Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (points H F k K (T := globalRing X.unop))
  map f := GrpCat.ofHom (Descended.pointsMap H F k K (globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    ext c
    simp [pointsMap, Point.map, globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    ext c
    simp [pointsMap, Point.map, globalPullback] <;> rfl

/-- Quotient representation on every scheme over Spec k. -/
def schemeRepresented :
    (pointPresheaf H F k K ⋙ forget GrpCat).RepresentableBy
      (Over.mk (projection H F k K)) := by
  refine { homEquiv := fun {X} =>
    ((affineOverHomEquiv (A := k) (DescendedCenterRing H F k K) X).trans
      (algebraPointsEquiv H F k K)), homEquiv_comp := ?_ }
  intro X Y f g
  apply Subtype.ext
  apply Point.ext H F
  change ((affineOverHomEquiv (A := k) (DescendedCenterRing H F k K) X (f ≫ g)).restrictScalars A).comp
      (universalPoint H F k K).coordinates =
    ((globalPullback f).restrictScalars A).comp
      (((affineOverHomEquiv (A := k) (DescendedCenterRing H F k K) Y g).restrictScalars A).comp
        (universalPoint H F k K).coordinates)
  exact (congrArg (fun φ : DescendedCenterRing H F k K →ₐ[k] globalRing X =>
    (φ.restrictScalars A).comp (universalPoint H F k K).coordinates)
      (affineOverHomEquiv_comp (A := k) (DescendedCenterRing H F k K) f g)).trans (by rfl)


/-- Genuine multiplication, identity and inverse diagrams on the closed residue center. -/
def groupObject : GrpObj (Over.mk (projection H F k K)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F k K) (schemeRepresented H F k K)

open scoped CategoryTheory.MonObj

/-- Scheme point multiplication is exactly the proved quotient subgroup law. -/
def schemePointsMulEquiv (X : Over (Base (A := k))) :
    letI := groupObject H F k K
    (X ⟶ Over.mk (projection H F k K)) ≃*
      points H F k K (T := globalRing X) := by
  letI := groupObject H F k K
  exact
    { toEquiv := (schemeRepresented H F k K).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F k K)
        (schemeRepresented H F k K)).hom.app (op X)).hom.map_mul }

/-- The closed-center morphism factors into the special fiber. -/
def comparison : Over.mk (projection H F k K) ⟶ LiftableReduction.ResidueGroup.fiberObject H F (K := k) :=
  Over.homMk
    (Limits.pullback.lift (centerMorphism H F k K) (projection H F k K)
      (projection_comp H F k K).symm) (by simp [LiftableReduction.ResidueGroup.fiberObject, Over.pullback])

/-- Comparing scheme points is the literal inclusion of the quotient subgroup. -/
theorem comparison_points (X : Over (Base (A := k)))
    (g : X ⟶ Over.mk (projection H F k K)) :
    LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X (g ≫ comparison H F k K) =
      (schemePointsMulEquiv H F k K X g).val := by
  apply Point.ext H F
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F))
      ((((Over.mapPullbackAdj (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k))).homEquiv X
        (Over.mk (flatClosureProjection H F))).symm (g ≫ comparison H F k K)).left)).hom r =
    (globalHomEquiv X.left (CommRingCat.of (DescendedCenterRing H F k K)) g.left).hom
      ((universalPoint H F k K).coordinates r)
  have he := congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r)
      (LiftableReduction.ResidueGroup.fiberAdjunction_left H F X (g ≫ comparison H F k K))
  have hc : ((g ≫ comparison H F k K).left ≫
      Limits.pullback.fst (flatClosureProjection H F) (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k))) =
        g.left ≫ centerMorphism H F k K := by
    change (g.left ≫ Limits.pullback.lift (centerMorphism H F k K)
      (projection H F k K) (projection_comp H F k K).symm) ≫
        Limits.pullback.fst (flatClosureProjection H F) (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := k)) = _
    exact (Category.assoc g.left _ _).trans
      (congrArg (fun z => g.left ≫ z) (Limits.pullback.lift_fst
        (centerMorphism H F k K) (projection H F k K) (projection_comp H F k K).symm))
  refine he.trans ((congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r) hc).trans ?_)
  exact congrArg (fun f : CommRingCat.of (CoordinateRing H F) ⟶ globalRing X => f r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of (CoordinateRing H F))
      (CommRingCat.of (DescendedCenterRing H F k K)) g.left
      (CommRingCat.ofHom ((universalPoint H F k K).coordinates).toRingHom))

/-- The center comparison is a homomorphism on every scheme's points. -/
def comparisonPointsHom (X : Over (Base (A := k))) :
    letI := groupObject H F k K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
    (X ⟶ Over.mk (projection H F k K)) →* (X ⟶ LiftableReduction.ResidueGroup.fiberObject H F (K := k)) := by
  letI := groupObject H F k K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
  exact (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).symm.toMonoidHom.comp
    ((points H F k K).subtype.comp (schemePointsMulEquiv H F k K X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := k)))
    (g : X ⟶ Over.mk (projection H F k K)) :
    comparisonPointsHom H F k K X g = g ≫ comparison H F k K := by
  letI := groupObject H F k K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
  apply (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).injective
  change (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X)
    ((LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).symm ((schemePointsMulEquiv H F k K X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (comparison_points H F k K X g).symm

open CartesianMonoidalCategory MonoidalCategory

/-- The center inclusion preserves multiplication and identity diagrams. -/
theorem comparison_isMonHom :
    letI := groupObject H F k K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
    IsMonHom (comparison H F k K) := by
  letI := groupObject H F k K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
  constructor
  · have h := (comparisonPointsHom H F k K (𝟙_ (Over (Base (A := k))))).map_one
    simpa only [comparisonPointsHom_eq, Hom.one_def, toUnit_unit,
      Category.id_comp] using h
  · have h := (comparisonPointsHom H F k K
      (Over.mk (projection H F k K) ⊗ Over.mk (projection H F k K))).map_mul
      (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The comparison is a monomorphism on the categorical special fiber. -/
theorem comparison_mono : Mono (comparison H F k K) := by
  letI := groupObject H F k K
  constructor
  intro X f g h
  apply (schemePointsMulEquiv H F k K X).injective
  apply Subtype.ext
  rw [← comparison_points H F k K X f, ← comparison_points H F k K X g, h]

/-- Inverse compatibility follows from the proved group diagrams. -/
theorem comparison_inv :
    letI := groupObject H F k K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
    GrpObj.inv ≫ comparison H F k K = comparison H F k K ≫ GrpObj.inv := by
  letI := groupObject H F k K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := k)
  letI := comparison_isMonHom H F k K
  exact GrpObj.inv_hom (comparison H F k K)

end CenterGroup

end Descended
end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- Group on the residue contraction. All scalar actions
come from D.reduction, without a descent/group/model certificate. -/
def geometricDescendedCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
        (fun _ => rfl)
    letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
    letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
      Ideal.Quotient.commRing _
    letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
    letI := Over.cartesianMonoidalCategory (Spec (.of κ))
    GrpObj (Over.mk (Descended.CenterGroup.projection L.gram F κ (AlgebraicClosure κ))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
      (fun _ => rfl)
  letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
  letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
    Ideal.Quotient.commRing _
  letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
  letI := Over.cartesianMonoidalCategory (Spec (.of κ))
  exact Descended.CenterGroup.groupObject L.gram F κ (AlgebraicClosure κ)

/-- The source contracted-center comparison preserves group diagrams. -/
theorem geometricDescendedCenterComparison_isMonHom (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
        (fun _ => rfl)
    letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
    letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
      Ideal.Quotient.commRing _
    letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
    letI := Over.cartesianMonoidalCategory (Spec (.of κ))
    letI := Descended.CenterGroup.groupObject L.gram F κ (AlgebraicClosure κ)
    letI := NaiveOrthogonal.FlatGroup.LiftableReduction.ResidueGroup.fiberGroupObject L.gram F (K := κ)
    IsMonHom (Descended.CenterGroup.comparison L.gram F κ (AlgebraicClosure κ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ)
      (fun _ => rfl)
  letI : CommRing (FiberRing L.gram F κ) := Algebra.TensorProduct.instCommRing
  letI : CommRing (DescendedCenterRing L.gram F κ (AlgebraicClosure κ)) :=
    Ideal.Quotient.commRing _
  letI : CommRing (CenterRing L.gram F (AlgebraicClosure κ)) := Ideal.Quotient.commRing _
  letI := Over.cartesianMonoidalCategory (Spec (.of κ))
  letI := Descended.CenterGroup.groupObject L.gram F κ (AlgebraicClosure κ)
  letI := NaiveOrthogonal.FlatGroup.LiftableReduction.ResidueGroup.fiberGroupObject L.gram F (K := κ)
  exact Descended.CenterGroup.comparison_isMonHom L.gram F κ (AlgebraicClosure κ)


end LocalDensityMass.BasedLattice
