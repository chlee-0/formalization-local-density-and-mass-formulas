import LocalDensityMass.Foundations.GroupCentres.EtaleReductionCenter
import LocalDensityMass.Foundations.GroupCentres.ResidueCenterGroup

/-! Group diagrams on the same scalar-extended full finite étale center.
The quotient subgroup is represented on every K-scheme. No scalar-surjectivity,
center formation/descent, or smooth-model premise is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (K : Type u) [Field K] [Algebra A K]
local instance : CommRing (FiberRing H F K) := Algebra.TensorProduct.instCommRing
local instance : CommRing (CenterRing H F K) := Ideal.Quotient.commRing _

variable {T U : Type*} [CommRing T] [Algebra A T] [Algebra K T] [IsScalarTower A K T]
  [CommRing U] [Algebra A U] [Algebra K U] [IsScalarTower A K U]

/-- Equations for points of the full-family quotient over a K-algebra. -/
def CenterCondition (x : Point H F T) : Prop :=
  ∀ r ∈ ideal H F K, scalarPoint H F K x r = 0

/-- A quotient algebra point gives an h closure point. -/
def pointOfCoordinates (f : CenterRing H F K →ₐ[K] T) : Point H F T :=
  Point.map H F (f.restrictScalars A) (universalPoint H F K)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The scalar universal point is exactly the existing center quotient. -/
theorem scalarPoint_universal :
    scalarPoint H F K (universalPoint H F K) = quotient H F K := by
  ext r
  change algebraMap K (CenterRing H F K) 1 * quotient H F K (1 ⊗ₜ[A] r) =
    quotient H F K (1 ⊗ₜ[A] r)
  rw [map_one, one_mul]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Point evaluation keeps every scalar-extended quotient coordinate. -/
theorem scalarPoint_pointOfCoordinates (f : CenterRing H F K →ₐ[K] T) :
    scalarPoint H F K (pointOfCoordinates H F K f) = f.comp (quotient H F K) := by
  rw [pointOfCoordinates, ← scalarPoint_natural, scalarPoint_universal]

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
theorem pointOfCoordinates_condition (f : CenterRing H F K →ₐ[K] T) :
    CenterCondition H F K (pointOfCoordinates H F K f) := by
  intro r hr
  rw [scalarPoint_pointOfCoordinates, AlgHom.comp_apply]
  change f (Ideal.Quotient.mk _ r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Exact quotient representation, before group operations are packaged. -/
def coordinatesEquiv : (CenterRing H F K →ₐ[K] T) ≃
    {x : Point H F T // CenterCondition H F K x} where
  toFun f := ⟨pointOfCoordinates H F K f, pointOfCoordinates_condition H F K f⟩
  invFun x := Ideal.Quotient.liftₐ _ (scalarPoint H F K x.val) x.property
  left_inv f := by
    apply AlgHom.ext
    intro c
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    change scalarPoint H F K (pointOfCoordinates H F K f) r = _
    rw [scalarPoint_pointOfCoordinates]
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Point.ext H F
    ext r
    change scalarPoint H F K x.val (1 ⊗ₜ[A] r) = x.val.coordinates r
    rw [scalarPoint_tmul, map_one, one_mul]

/-- Descended counit gives the h identity. -/
theorem pointOfCoordinates_counit : pointOfCoordinates H F K (centerCounit H F K) = 1 := by
  exact (centerPoint_universal H F K (identityLift H F K)).trans (identityLift_reduce H F K)

/-- Descended coinverse gives the h inverse. -/
theorem pointOfCoordinates_coinverse :
    pointOfCoordinates H F K (centerCoinverse H F K) = (universalPoint H F K)⁻¹ := by
  apply Point.ext H F
  ext r
  change inverseCoordinates H F K (1 ⊗ₜ[A] r) = _
  rw [inverseCoordinates, scalarPoint_tmul, map_one, one_mul]

/-- Product of the two quotient universal points. -/
def universalProduct : Point H F (CenterRing H F K ⊗[K] CenterRing H F K) :=
  Point.map H F ((Algebra.TensorProduct.includeLeft : CenterRing H F K →ₐ[K]
    (CenterRing H F K ⊗[K] CenterRing H F K)).restrictScalars A) (universalPoint H F K) *
  Point.map H F (Algebra.TensorProduct.includeRight.restrictScalars A) (universalPoint H F K)

/-- Descended comultiplication gives the literal product of the universal points. -/
theorem pointOfCoordinates_comultiplication :
    pointOfCoordinates H F K (centerComultiplication H F K) = universalProduct H F K := by
  apply Point.ext H F
  ext r
  change productCoordinates H F K (1 ⊗ₜ[A] r) = _
  rw [productCoordinates, scalarPoint_tmul, map_one, one_mul]
  rfl

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- Every scalar-algebra map preserves the quotient point construction. -/
theorem pointOfCoordinates_natural (f : CenterRing H F K →ₐ[K] T) (φ : T →ₐ[K] U) :
    pointOfCoordinates H F K (φ.comp f) = Point.map H F (φ.restrictScalars A)
      (pointOfCoordinates H F K f) := by
  apply Point.ext H F
  rfl

theorem pointOfCoordinates_one :
    pointOfCoordinates H F K ((Algebra.ofId K T).comp (centerCounit H F K)) = 1 := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_counit]
  exact (Point.mapHom H F ((Algebra.ofId K T).restrictScalars A)).map_one

theorem pointOfCoordinates_inv (f : CenterRing H F K →ₐ[K] T) :
    pointOfCoordinates H F K (f.comp (centerCoinverse H F K)) =
      (pointOfCoordinates H F K f)⁻¹ := by
  rw [pointOfCoordinates_natural, pointOfCoordinates_coinverse, point_map_inv]
  rfl

theorem pointOfCoordinates_mul (f g : CenterRing H F K →ₐ[K] T) :
    pointOfCoordinates H F K ((Algebra.TensorProduct.lift f g
      (fun _ _ => Commute.all _ _)).comp (centerComultiplication H F K)) =
      pointOfCoordinates H F K f * pointOfCoordinates H F K g := by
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

/-- Derived quotient equations define a subgroup over every commutative K-algebra. -/
def centerPoints : Subgroup (Point H F T) where
  carrier := {x | CenterCondition H F K x}
  one_mem' := by
    rw [← pointOfCoordinates_one H F K (T := T)]
    exact pointOfCoordinates_condition H F K _
  mul_mem' := by
    intro x y hx hy
    let f := (coordinatesEquiv H F K).symm ⟨x, hx⟩
    let g := (coordinatesEquiv H F K).symm ⟨y, hy⟩
    have hf : pointOfCoordinates H F K f = x :=
      congrArg Subtype.val ((coordinatesEquiv H F K).apply_symm_apply ⟨x, hx⟩)
    have hg : pointOfCoordinates H F K g = y :=
      congrArg Subtype.val ((coordinatesEquiv H F K).apply_symm_apply ⟨y, hy⟩)
    rw [← hf, ← hg, ← pointOfCoordinates_mul]
    exact pointOfCoordinates_condition H F K _
  inv_mem' := by
    intro x hx
    let f := (coordinatesEquiv H F K).symm ⟨x, hx⟩
    have hf : pointOfCoordinates H F K f = x :=
      congrArg Subtype.val ((coordinatesEquiv H F K).apply_symm_apply ⟨x, hx⟩)
    rw [← hf, ← pointOfCoordinates_inv]
    exact pointOfCoordinates_condition H F K _

def algebraPointsEquiv : (CenterRing H F K →ₐ[K] T) ≃ centerPoints H F K (T := T) :=
  coordinatesEquiv H F K

/-- Naturality of the center equations, without flatness or nontriviality. -/
theorem centerPoints_map (φ : T →ₐ[K] U) {x : Point H F T}
    (hx : x ∈ centerPoints H F K) :
    Point.map H F (φ.restrictScalars A) x ∈ centerPoints H F K := by
  intro r hr
  rw [← scalarPoint_natural, AlgHom.comp_apply, hx r hr, map_zero]

def pointsMap (φ : T →ₐ[K] U) : centerPoints H F K (T := T) →* centerPoints H F K (T := U) where
  toFun x := ⟨Point.map H F (φ.restrictScalars A) x.val, centerPoints_map H F K φ x.property⟩
  map_one' := Subtype.ext ((Point.mapHom H F (φ.restrictScalars A)).map_one)
  map_mul' x y := Subtype.ext ((Point.mapHom H F (φ.restrictScalars A)).map_mul x.val y.val)


namespace CenterGroup

local instance (priority := 50) globalAlgebraA (X : Over (Base (A := K))) :
    Algebra A (globalRing X) := LiftableReduction.ResidueGroup.globalAlgebraA X
local instance globalTower (X : Over (Base (A := K))) : IsScalarTower A K (globalRing X) :=
  LiftableReduction.ResidueGroup.globalTower X

/-- The same full-family scalar-extended quotient, as an affine scheme. -/
def centerScheme : Scheme := Spec (.of (CenterRing H F K))

def projection : centerScheme H F K ⟶ Base (A := K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing H F K)))

def centerMorphism : centerScheme H F K ⟶ flatClosureScheme H F :=
  Spec.map (CommRingCat.ofHom (universalPoint H F K).coordinates.toRingHom)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The coordinate comparison has its scalar base equation. -/
theorem projection_comp : projection H F K ≫ LiftableReduction.ResidueGroup.scalarMorphism (A := A) =
    centerMorphism H F K ≫ flatClosureProjection H F := by
  let f : CommRingCat.of A ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap A K)
  let g : CommRingCat.of K ⟶ CommRingCat.of (CenterRing H F K) :=
    CommRingCat.ofHom (algebraMap K (CenterRing H F K))
  let b : CommRingCat.of A ⟶ CommRingCat.of (CoordinateRing H F) :=
    CommRingCat.ofHom (algebraMap A (CoordinateRing H F))
  let q : CommRingCat.of (CoordinateRing H F) ⟶ CommRingCat.of (CenterRing H F K) :=
    CommRingCat.ofHom (universalPoint H F K).coordinates.toRingHom
  have he : f ≫ g = b ≫ q := by
    ext a
    exact ((universalPoint H F K).coordinates.commutes a).symm
  exact (Spec.map_comp f g).symm.trans
    ((congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (CenterRing H F K) =>
      Spec.map h) he).trans (Spec.map_comp b q))

attribute [local instance] Over.cartesianMonoidalCategory
/-- All residue-field schemes, with the global-section scalar maps. -/
def pointPresheaf : (Over (Base (A := K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (centerPoints H F K (T := globalRing X.unop))
  map f := GrpCat.ofHom (EtaleReduction.pointsMap H F K (globalPullback f.unop))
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

/-- Quotient representation on every scheme over Spec K. -/
def schemeRepresented :
    (pointPresheaf H F K ⋙ forget GrpCat).RepresentableBy
      (Over.mk (projection H F K)) := by
  refine { homEquiv := fun {X} =>
    ((affineOverHomEquiv (A := K) (CenterRing H F K) X).trans
      (algebraPointsEquiv H F K)), homEquiv_comp := ?_ }
  intro X Y f g
  apply Subtype.ext
  apply Point.ext H F
  change ((affineOverHomEquiv (A := K) (CenterRing H F K) X (f ≫ g)).restrictScalars A).comp
      (universalPoint H F K).coordinates =
    ((globalPullback f).restrictScalars A).comp
      (((affineOverHomEquiv (A := K) (CenterRing H F K) Y g).restrictScalars A).comp
        (universalPoint H F K).coordinates)
  exact (congrArg (fun φ : CenterRing H F K →ₐ[K] globalRing X =>
    (φ.restrictScalars A).comp (universalPoint H F K).coordinates)
      (affineOverHomEquiv_comp (A := K) (CenterRing H F K) f g)).trans (by rfl)


/-- Genuine multiplication, identity and inverse diagrams on the closed residue center. -/
def groupObject : GrpObj (Over.mk (projection H F K)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F K) (schemeRepresented H F K)

open scoped CategoryTheory.MonObj

/-- Scheme point multiplication is exactly the proved quotient subgroup law. -/
def schemePointsMulEquiv (X : Over (Base (A := K))) :
    letI := groupObject H F K
    (X ⟶ Over.mk (projection H F K)) ≃*
      centerPoints H F K (T := globalRing X) := by
  letI := groupObject H F K
  exact
    { toEquiv := (schemeRepresented H F K).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F K)
        (schemeRepresented H F K)).hom.app (op X)).hom.map_mul }

/-- The closed-center morphism factors into the special fiber. -/
def comparison : Over.mk (projection H F K) ⟶ LiftableReduction.ResidueGroup.fiberObject H F (K := K) :=
  Over.homMk
    (Limits.pullback.lift (centerMorphism H F K) (projection H F K)
      (projection_comp H F K).symm) (by simp [LiftableReduction.ResidueGroup.fiberObject, Over.pullback])

/-- Comparing scheme points is the literal inclusion of the quotient subgroup. -/
theorem comparison_points (X : Over (Base (A := K)))
    (g : X ⟶ Over.mk (projection H F K)) :
    LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X (g ≫ comparison H F K) =
      (schemePointsMulEquiv H F K X g).val := by
  apply Point.ext H F
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F))
      ((((Over.mapPullbackAdj (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K))).homEquiv X
        (Over.mk (flatClosureProjection H F))).symm (g ≫ comparison H F K)).left)).hom r =
    (globalHomEquiv X.left (CommRingCat.of (CenterRing H F K)) g.left).hom
      ((universalPoint H F K).coordinates r)
  have he := congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r)
      (LiftableReduction.ResidueGroup.fiberAdjunction_left H F X (g ≫ comparison H F K))
  have hc : ((g ≫ comparison H F K).left ≫
      Limits.pullback.fst (flatClosureProjection H F) (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K))) =
        g.left ≫ centerMorphism H F K := by
    change (g.left ≫ Limits.pullback.lift (centerMorphism H F K)
      (projection H F K) (projection_comp H F K).symm) ≫
        Limits.pullback.fst (flatClosureProjection H F) (LiftableReduction.ResidueGroup.scalarMorphism (A := A) (K := K)) = _
    exact (Category.assoc g.left _ _).trans
      (congrArg (fun z => g.left ≫ z) (Limits.pullback.lift_fst
        (centerMorphism H F K) (projection H F K) (projection_comp H F K).symm))
  refine he.trans ((congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r) hc).trans ?_)
  exact congrArg (fun f : CommRingCat.of (CoordinateRing H F) ⟶ globalRing X => f r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of (CoordinateRing H F))
      (CommRingCat.of (CenterRing H F K)) g.left
      (CommRingCat.ofHom ((universalPoint H F K).coordinates).toRingHom))

/-- The center comparison is a homomorphism on every scheme's points. -/
def comparisonPointsHom (X : Over (Base (A := K))) :
    letI := groupObject H F K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
    (X ⟶ Over.mk (projection H F K)) →* (X ⟶ LiftableReduction.ResidueGroup.fiberObject H F (K := K)) := by
  letI := groupObject H F K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
  exact (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).symm.toMonoidHom.comp
    ((centerPoints H F K).subtype.comp (schemePointsMulEquiv H F K X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := K)))
    (g : X ⟶ Over.mk (projection H F K)) :
    comparisonPointsHom H F K X g = g ≫ comparison H F K := by
  letI := groupObject H F K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
  apply (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).injective
  change (LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X)
    ((LiftableReduction.ResidueGroup.fiberPointsMulEquiv H F X).symm ((schemePointsMulEquiv H F K X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (comparison_points H F K X g).symm

open CartesianMonoidalCategory MonoidalCategory

/-- The center inclusion preserves multiplication and identity diagrams. -/
theorem comparison_isMonHom :
    letI := groupObject H F K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
    IsMonHom (comparison H F K) := by
  letI := groupObject H F K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
  constructor
  · have h := (comparisonPointsHom H F K (𝟙_ (Over (Base (A := K))))).map_one
    simpa only [comparisonPointsHom_eq, Hom.one_def, toUnit_unit,
      Category.id_comp] using h
  · have h := (comparisonPointsHom H F K
      (Over.mk (projection H F K) ⊗ Over.mk (projection H F K))).map_mul
      (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The comparison is a monomorphism on the categorical special fiber. -/
theorem comparison_mono : Mono (comparison H F K) := by
  letI := groupObject H F K
  constructor
  intro X f g h
  apply (schemePointsMulEquiv H F K X).injective
  apply Subtype.ext
  rw [← comparison_points H F K X f, ← comparison_points H F K X g, h]

/-- Inverse compatibility follows from the proved group diagrams. -/
theorem comparison_inv :
    letI := groupObject H F K
    letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
    GrpObj.inv ≫ comparison H F K = comparison H F K ≫ GrpObj.inv := by
  letI := groupObject H F K
  letI := LiftableReduction.ResidueGroup.fiberGroupObject H F (K := K)
  letI := comparison_isMonHom H F K
  exact GrpObj.inv_hom (comparison H F K)

end CenterGroup

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- The reduction gives the full-family center group over any residue extension. -/
def residueEtaleCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ)
    (K : Type u) [Field K] [Algebra κ K] :
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI := Over.cartesianMonoidalCategory (Spec (.of K))
    GrpObj (Over.mk (NaiveOrthogonal.FlatGroup.EtaleReduction.CenterGroup.projection L.gram F K)) := by
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI := Over.cartesianMonoidalCategory (Spec (.of K))
  exact NaiveOrthogonal.FlatGroup.EtaleReduction.CenterGroup.groupObject L.gram F K

/-- Genuine full-family group over the canonical ambient residue closure; no descent is inferred. -/
def geometricEtaleCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := Over.cartesianMonoidalCategory (Spec (.of (AlgebraicClosure κ)))
    GrpObj (Over.mk (NaiveOrthogonal.FlatGroup.EtaleReduction.CenterGroup.projection
      L.gram F (AlgebraicClosure κ))) := residueEtaleCenterGroup L D (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
