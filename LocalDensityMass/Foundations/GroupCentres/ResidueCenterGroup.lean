import LocalDensityMass.Foundations.GroupCentres.ReductionCenterProduct

/-! Group diagrams on the scalar-residue reduction center.
The scalar reduction is surjective. No full unramified center is identified. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction
namespace ResidueGroup
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable {O K : Type u} [CommRing O] [Algebra A O] [Field K] [Algebra A K]
variable (ρ : O →ₐ[A] K) (hK : Function.Surjective (algebraMap A K))

/-- Scalar-field base change of Spec A. -/
def scalarMorphism : Base (A := K) ⟶ Base (A := A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A K))

/-- View a residue-field test as a scheme over A, with its given base map. -/
def baseTest (X : Over (Base (A := K))) : Over (Base (A := A)) :=
  (Over.map (scalarMorphism (A := A) (K := K))).obj X

def globalAlgebraA (X : Over (Base (A := K))) : Algebra A (globalRing X) :=
  globalAlgebra (baseTest (A := A) X)

attribute [local instance 50] globalAlgebraA

omit [IsDomain A] [IsDedekindDomain A] in
theorem globalTower (X : Over (Base (A := K))) : IsScalarTower A K (globalRing X) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact congrArg (fun f : CommRingCat.of A ⟶ globalRing X => f a)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of A) (CommRingCat.of K)
      X.hom (CommRingCat.ofHom (algebraMap A K)))

attribute [local instance] globalTower

/-- Literal scalar-field structure on the closed center. -/
def projection : centerScheme H F ρ ⟶ Base (A := K) :=
  Spec.map (CommRingCat.ofHom (centerResidueMap H F ρ hK))

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The closed-center map has its scalar-field base equation. -/
theorem projection_comp : projection H F ρ hK ≫ scalarMorphism (A := A) =
    centerMorphism H F ρ ≫ flatClosureProjection H F := by
  let f : CommRingCat.of A ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap A K)
  let g : CommRingCat.of K ⟶ CommRingCat.of (CenterRing H F ρ) :=
    CommRingCat.ofHom (centerResidueMap H F ρ hK)
  let b : CommRingCat.of A ⟶ CommRingCat.of (CoordinateRing H F) :=
    CommRingCat.ofHom (algebraMap A (CoordinateRing H F))
  let q : CommRingCat.of (CoordinateRing H F) ⟶ CommRingCat.of (CenterRing H F ρ) :=
    CommRingCat.ofHom (centerQuotient H F ρ).toRingHom
  have he : f ≫ g = b ≫ q := by
    ext a
    exact (centerResidueMap_scalar H F ρ hK a).trans
      ((centerQuotient H F ρ).commutes a).symm
  exact (Spec.map_comp f g).symm.trans
    ((congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (CenterRing H F ρ) =>
      Spec.map h) he).trans (Spec.map_comp b q))

variable {T U : Type*} [CommRing T] [Algebra A T] [Algebra K T] [IsScalarTower A K T]
  [CommRing U] [Algebra A U] [Algebra K U] [IsScalarTower A K U]

/-- Scalar-algebra maps give homomorphisms of represented center subgroups. -/
def pointsMap (f : T →ₐ[K] U) : centerPoints H F ρ hK (T := T) →*
    centerPoints H F ρ hK (T := U) where
  toFun x := ⟨Point.map H F (f.restrictScalars A) x.val,
    centerPoints_map H F ρ hK (f.restrictScalars A) x.property⟩
  map_one' := Subtype.ext ((Point.mapHom H F (f.restrictScalars A)).map_one)
  map_mul' x y := Subtype.ext ((Point.mapHom H F (f.restrictScalars A)).map_mul x.val y.val)

/-- Scalar-field algebra points represent the same literal quotient subgroup. -/
def algebraPointsEquiv :
    letI := centerResidueAlgebra H F ρ hK
    letI := centerResidueTower H F ρ hK
    (CenterRing H F ρ →ₐ[K] T) ≃ centerPoints H F ρ hK (T := T) := by
  letI := centerResidueAlgebra H F ρ hK
  letI := centerResidueTower H F ρ hK
  let E : (CenterRing H F ρ →ₐ[K] T) ≃ (CenterRing H F ρ →ₐ[A] T) :=
    { toFun := AlgHom.restrictScalars A
      invFun := AlgHom.extendScalarsOfSurjective hK
      left_inv := fun f => by ext c; rfl
      right_inv := fun f => by ext c; rfl }
  exact E.trans (centerPointsEquiv H F ρ hK)

/-- All residue-field schemes, with the global-section scalar maps. -/
def pointPresheaf : (Over (Base (A := K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (centerPoints H F ρ hK (T := globalRing X.unop))
  map f := GrpCat.ofHom (pointsMap H F ρ hK (globalPullback f.unop))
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
    (pointPresheaf H F ρ hK ⋙ forget GrpCat).RepresentableBy
      (Over.mk (projection H F ρ hK)) := by
  letI := centerResidueAlgebra H F ρ hK
  letI := centerResidueTower H F ρ hK
  refine { homEquiv := fun {X} =>
    ((affineOverHomEquiv (A := K) (CenterRing H F ρ) X).trans
      (algebraPointsEquiv H F ρ hK)), homEquiv_comp := ?_ }
  intro X Y f g
  apply Subtype.ext
  apply Point.ext H F
  change ((affineOverHomEquiv (A := K) (CenterRing H F ρ) X (f ≫ g)).restrictScalars A).comp
      (centerQuotient H F ρ) =
    ((globalPullback f).restrictScalars A).comp
      (((affineOverHomEquiv (A := K) (CenterRing H F ρ) Y g).restrictScalars A).comp
        (centerQuotient H F ρ))
  exact (congrArg (fun φ : CenterRing H F ρ →ₐ[K] globalRing X =>
    (φ.restrictScalars A).comp (centerQuotient H F ρ))
      (affineOverHomEquiv_comp (A := K) (CenterRing H F ρ) f g)).trans (by rfl)

attribute [local instance] Over.cartesianMonoidalCategory

/-- Genuine multiplication, identity and inverse diagrams on the closed residue center. -/
def groupObject : GrpObj (Over.mk (projection H F ρ hK)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F ρ hK) (schemeRepresented H F ρ hK)

open scoped CategoryTheory.MonObj

/-- Scheme point multiplication is exactly the proved quotient subgroup law. -/
def schemePointsMulEquiv (X : Over (Base (A := K))) :
    letI := groupObject H F ρ hK
    (X ⟶ Over.mk (projection H F ρ hK)) ≃*
      centerPoints H F ρ hK (T := globalRing X) := by
  letI := groupObject H F ρ hK
  exact
    { toEquiv := (schemeRepresented H F ρ hK).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F ρ hK)
        (schemeRepresented H F ρ hK)).hom.app (op X)).hom.map_mul }


/-- Literal categorical special fiber of the already proved flat group. -/
def fiberObject : Over (Base (A := K)) :=
  (Over.pullback (scalarMorphism (A := A) (K := K))).obj
    (Over.mk (flatClosureProjection H F))

/-- The closure point group on residue-field schemes. -/
def fiberPointPresheaf : (Over (Base (A := K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point H F (globalRing X.unop))
  map f := GrpCat.ofHom (Point.mapHom H F ((globalPullback f.unop).restrictScalars A))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext H F
    ext c
    simp [Point.mapHom, Point.map, globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext H F
    ext c
    simp [Point.mapHom, Point.map, globalPullback] <;> rfl

/-- Pullback adjunction and the prior affine closure representation give the
special-fiber representation on all schemes over K. -/
def fiberRepresented :
    (fiberPointPresheaf H F (K := K) ⋙ forget GrpCat).RepresentableBy
      (fiberObject H F (K := K)) where
  homEquiv {X} :=
    (((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv X
      (Over.mk (flatClosureProjection H F))).symm).trans
      (FlatGroup.schemeRepresented H F).homEquiv
  homEquiv_comp {X Y} f g := by
    apply Point.ext H F
    change affineOverHomEquiv (CoordinateRing H F) _
        (((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv _ _).symm
          (f ≫ g)) =
      ((globalPullback f).restrictScalars A).comp
        (affineOverHomEquiv (CoordinateRing H F) _
          (((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv _ _).symm g))
    have he := (Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv_naturality_left_symm f g
    exact (congrArg (fun z => affineOverHomEquiv (CoordinateRing H F)
      ((Over.map (scalarMorphism (A := A) (K := K))).obj X) z) he).trans
      ((affineOverHomEquiv_comp (CoordinateRing H F)
        ((Over.map (scalarMorphism (A := A) (K := K))).map f)
        (((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv Y
          (Over.mk (flatClosureProjection H F))).symm g)).trans (by rfl))

/-- Genuine group diagrams on the literal pullback, with no smooth model. -/
def fiberGroupObject : GrpObj (fiberObject H F (K := K)) :=
  GrpObj.ofRepresentableBy _ (fiberPointPresheaf H F (K := K)) (fiberRepresented H F (K := K))

def fiberPointsMulEquiv (X : Over (Base (A := K))) :
    letI := fiberGroupObject H F (K := K)
    (X ⟶ fiberObject H F (K := K)) ≃* Point H F (globalRing X) := by
  letI := fiberGroupObject H F (K := K)
  exact
    { toEquiv := (fiberRepresented H F (K := K)).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (fiberPointPresheaf H F (K := K))
        (fiberRepresented H F (K := K))).hom.app (op X)).hom.map_mul }

/-- The closed-center morphism factors into the special fiber. -/
def comparison : Over.mk (projection H F ρ hK) ⟶ fiberObject H F (K := K) :=
  Over.homMk
    (Limits.pullback.lift (centerMorphism H F ρ) (projection H F ρ hK)
      (projection_comp H F ρ hK).symm) (by simp [fiberObject, Over.pullback])

/-- The pullback adjunction keeps its first projection. -/
theorem fiberAdjunction_left (X : Over (Base (A := K)))
    (f : X ⟶ fiberObject H F (K := K)) :
    (((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv X
      (Over.mk (flatClosureProjection H F))).symm f).left =
      f.left ≫ Limits.pullback.fst (flatClosureProjection H F)
        (scalarMorphism (A := A) (K := K)) := by
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Comparing scheme points is the literal inclusion of the quotient subgroup. -/
theorem comparison_points (X : Over (Base (A := K)))
    (g : X ⟶ Over.mk (projection H F ρ hK)) :
    fiberPointsMulEquiv H F X (g ≫ comparison H F ρ hK) =
      (schemePointsMulEquiv H F ρ hK X g).val := by
  letI := centerResidueAlgebra H F ρ hK
  letI := centerResidueTower H F ρ hK
  apply Point.ext H F
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F))
      ((((Over.mapPullbackAdj (scalarMorphism (A := A) (K := K))).homEquiv X
        (Over.mk (flatClosureProjection H F))).symm (g ≫ comparison H F ρ hK)).left)).hom r =
    (globalHomEquiv X.left (CommRingCat.of (CenterRing H F ρ)) g.left).hom
      (centerQuotient H F ρ r)
  have he := congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r)
      (fiberAdjunction_left H F X (g ≫ comparison H F ρ hK))
  have hc : ((g ≫ comparison H F ρ hK).left ≫
      Limits.pullback.fst (flatClosureProjection H F) (scalarMorphism (A := A) (K := K))) =
        g.left ≫ centerMorphism H F ρ := by
    change (g.left ≫ Limits.pullback.lift (centerMorphism H F ρ)
      (projection H F ρ hK) (projection_comp H F ρ hK).symm) ≫
        Limits.pullback.fst (flatClosureProjection H F) (scalarMorphism (A := A) (K := K)) = _
    exact (Category.assoc g.left _ _).trans
      (congrArg (fun z => g.left ≫ z) (Limits.pullback.lift_fst
        (centerMorphism H F ρ) (projection H F ρ hK) (projection_comp H F ρ hK).symm))
  refine he.trans ((congrArg (fun f : X.left ⟶ flatClosureScheme H F =>
    (globalHomEquiv X.left (CommRingCat.of (CoordinateRing H F)) f).hom r) hc).trans ?_)
  exact congrArg (fun f : CommRingCat.of (CoordinateRing H F) ⟶ globalRing X => f r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of (CoordinateRing H F))
      (CommRingCat.of (CenterRing H F ρ)) g.left
      (CommRingCat.ofHom (centerQuotient H F ρ).toRingHom))

/-- The center comparison is a homomorphism on every scheme's points. -/
def comparisonPointsHom (X : Over (Base (A := K))) :
    letI := groupObject H F ρ hK
    letI := fiberGroupObject H F (K := K)
    (X ⟶ Over.mk (projection H F ρ hK)) →* (X ⟶ fiberObject H F (K := K)) := by
  letI := groupObject H F ρ hK
  letI := fiberGroupObject H F (K := K)
  exact (fiberPointsMulEquiv H F X).symm.toMonoidHom.comp
    ((centerPoints H F ρ hK).subtype.comp (schemePointsMulEquiv H F ρ hK X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := K)))
    (g : X ⟶ Over.mk (projection H F ρ hK)) :
    comparisonPointsHom H F ρ hK X g = g ≫ comparison H F ρ hK := by
  letI := groupObject H F ρ hK
  letI := fiberGroupObject H F (K := K)
  apply (fiberPointsMulEquiv H F X).injective
  change (fiberPointsMulEquiv H F X)
    ((fiberPointsMulEquiv H F X).symm ((schemePointsMulEquiv H F ρ hK X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (comparison_points H F ρ hK X g).symm

open CartesianMonoidalCategory MonoidalCategory

/-- The center inclusion preserves multiplication and identity diagrams. -/
theorem comparison_isMonHom :
    letI := groupObject H F ρ hK
    letI := fiberGroupObject H F (K := K)
    IsMonHom (comparison H F ρ hK) := by
  letI := groupObject H F ρ hK
  letI := fiberGroupObject H F (K := K)
  constructor
  · have h := (comparisonPointsHom H F ρ hK (𝟙_ (Over (Base (A := K))))).map_one
    simpa only [comparisonPointsHom_eq, Hom.one_def, toUnit_unit,
      Category.id_comp] using h
  · have h := (comparisonPointsHom H F ρ hK
      (Over.mk (projection H F ρ hK) ⊗ Over.mk (projection H F ρ hK))).map_mul
      (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd, Category.id_comp,
      lift_fst_comp_snd_comp] using h

/-- The comparison is a monomorphism on the categorical special fiber. -/
theorem comparison_mono : Mono (comparison H F ρ hK) := by
  letI := groupObject H F ρ hK
  constructor
  intro X f g h
  apply (schemePointsMulEquiv H F ρ hK X).injective
  apply Subtype.ext
  rw [← comparison_points H F ρ hK X f, ← comparison_points H F ρ hK X g, h]

/-- Inverse compatibility follows from the proved group diagrams. -/
theorem comparison_inv :
    letI := groupObject H F ρ hK
    letI := fiberGroupObject H F (K := K)
    GrpObj.inv ≫ comparison H F ρ hK = comparison H F ρ hK ≫ GrpObj.inv := by
  letI := groupObject H F ρ hK
  letI := fiberGroupObject H F (K := K)
  letI := comparison_isMonHom H F ρ hK
  exact GrpObj.inv_hom (comparison H F ρ hK)

end ResidueGroup
end LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- The reduction supplies a residue-center group without
any scalar-surjectivity, subgroup-law or special-fiber comparison certificate. -/
def integralReductionCenterGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := Over.cartesianMonoidalCategory (Spec (.of κ))
    GrpObj (Over.mk (NaiveOrthogonal.FlatGroup.LiftableReduction.ResidueGroup.projection
      L.gram F (Algebra.ofId A κ) D.reduction_surjective)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := Over.cartesianMonoidalCategory (Spec (.of κ))
  exact NaiveOrthogonal.FlatGroup.LiftableReduction.ResidueGroup.groupObject
    L.gram F (Algebra.ofId A κ) D.reduction_surjective

end LocalDensityMass.BasedLattice
