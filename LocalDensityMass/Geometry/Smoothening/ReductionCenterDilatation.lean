import LocalDensityMass.Foundations.FlatDescent.FlatSchemeFactorization
import LocalDensityMass.Foundations.GroupCentres.ReductionCenterProduct

/-! Group-centered saturated dilatation of the specified scalar-residue center.
The full unramified center and smoothening termination remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction
namespace DilatationGroup
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable {O K : Type u} [CommRing O] [Algebra A O] [Field K] [Algebra A K]
variable (ρ : O →ₐ[A] K) (hK : Function.Surjective (algebraMap A K))
variable (π : A) (hker : RingHom.ker (algebraMap A K) = Ideal.span ({π} : Set A))
variable (T : Type*) [CommRing T] [Algebra A T]

abbrev Residue := T ⧸ Ideal.span ({algebraMap A T π} : Set T)

/-- The scalar quotient acquires K scalars from the residue kernel. -/
def residueScalarMap : K →+* Residue π T :=
  (algebraMap A K).liftOfSurjective hK ⟨algebraMap A (Residue π T), by
    intro a ha
    change algebraMap A (Residue π T) a = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hker ▸ ha)
    rw [Ideal.mem_span_singleton]
    change algebraMap A T π ∣ algebraMap A T a
    exact ⟨algebraMap A T b, by simpa using congrArg (algebraMap A T) hb⟩⟩

def residueAlgebra : Algebra K (Residue π T) := (residueScalarMap hK π hker T).toAlgebra

omit [IsDomain A] [IsDedekindDomain A] in
theorem residueTower :
    letI := residueAlgebra hK π hker T
    IsScalarTower A K (Residue π T) := by
  letI := residueAlgebra hK π hker T
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap A (Residue π T) a = residueScalarMap hK π hker T (algebraMap A K a)
  rw [residueScalarMap, RingHom.liftOfSurjective_comp_apply]

/-- Closure points whose literal reduction factors through the proved center. -/
def conditionPoints : Subgroup (Point H F T) := by
  letI := residueAlgebra hK π hker T
  letI := residueTower hK π hker T
  exact (centerPoints H F ρ hK (T := Residue π T)).comap
    (Point.mapHom H F (Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))))

/-- The geometric reduction condition is exactly divisibility of every center equation. -/
theorem mem_conditionPoints (x : Point H F T) :
    x ∈ conditionPoints H F ρ hK π hker T ↔
      ∀ r ∈ ideal H F ρ, algebraMap A T π ∣ x.coordinates r := by
  change (∀ r ∈ ideal H F ρ,
    Ideal.Quotient.mk (Ideal.span ({algebraMap A T π} : Set T)) (x.coordinates r) = 0) ↔ _
  simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Derived finite generators give precisely the same condition. -/
theorem condition_iff_generators (x : Point H F T) :
    x ∈ conditionPoints H F ρ hK π hker T ↔
      AffineDilatation.CenterCondition A (CoordinateRing H F) π (generators H F ρ) x.coordinates := by
  rw [mem_conditionPoints]
  constructor
  · intro hx j
    exact hx _ (generators_span H F ρ ▸ Ideal.subset_span ⟨j, rfl⟩)
  · intro hx r hr
    let q := Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))
    have hz : ideal H F ρ ≤ RingHom.ker (q.comp x.coordinates) := by
      rw [← generators_span H F ρ]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hx j))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hz hr))

variable {T} {U : Type*} [CommRing U] [Algebra A U]

/-- Every algebra map preserves the center divisibility subgroup. -/
def pointsMap (f : T →ₐ[A] U) : conditionPoints H F ρ hK π hker T →*
    conditionPoints H F ρ hK π hker U where
  toFun x := ⟨Point.map H F f x.val, by
    rw [mem_conditionPoints]
    have hx := (mem_conditionPoints H F ρ hK π hker T x.val).mp x.property
    intro r hr
    obtain ⟨b, hb⟩ := hx r hr
    refine ⟨f b, ?_⟩
    change f (x.val.coordinates r) = algebraMap A U π * f b
    rw [← f.commutes π, ← map_mul]
    exact congrArg f hb⟩
  map_one' := Subtype.ext ((Point.mapHom H F f).map_one)
  map_mul' x y := Subtype.ext ((Point.mapHom H F f).map_mul x.val y.val)

/-- Flat-target representation retains the literal saturated dilatation. -/
def pointsEquiv [Module.IsTorsionFree A T] (hπ : π ≠ 0) :
    (DilatationRing H F ρ π →ₐ[A] T) ≃ conditionPoints H F ρ hK π hker T where
  toFun f := ⟨⟨f.comp (AffineDilatation.comparison A F _ π (generators H F ρ))⟩,
    (condition_iff_generators H F ρ hK π hker T _).mpr
      (AffineDilatation.centerCondition_of_factor A F _ π _ f)⟩
  invFun x := AffineDilatation.lift A F _ π (generators H F ρ) x.val.coordinates
    ((condition_iff_generators H F ρ hK π hker T _).mp x.property)
  left_inv f := AffineDilatation.hom_ext A F _ π (generators H F ρ) hπ _ f
    (AffineDilatation.lift_comparison A F _ π _ _ _)
  right_inv x := Subtype.ext (Point.ext H F
    (AffineDilatation.lift_comparison A F _ π _ x.val.coordinates _))

/-- Exact point comparison commutes with every map between torsion-free targets. -/
theorem pointsEquiv_natural [Module.IsTorsionFree A T] [Module.IsTorsionFree A U]
    (hπ : π ≠ 0) (f : T →ₐ[A] U) (g : DilatationRing H F ρ π →ₐ[A] T) :
    pointsEquiv H F ρ hK π hker hπ (f.comp g) =
      pointsMap H F ρ hK π hker f (pointsEquiv H F ρ hK π hker hπ g) := by
  apply Subtype.ext
  apply Point.ext H F
  rfl


attribute [local instance] Over.cartesianMonoidalCategory
open CartesianMonoidalCategory MonoidalCategory Limits

/-- Flat tests need no affine, qcqs or finite-type restriction. -/
def flatTest : ObjectProperty (Over (Base (A := A))) := fun X => Flat X.hom

instance flatTest_isMonoidal : (flatTest (A := A)).IsMonoidal where
  prop_unit := by change Flat (𝟙 _); infer_instance
  prop_tensor X Y hX hY := by
    letI : Flat X.hom := hX
    letI : Flat Y.hom := hY
    change Flat (pullback.fst X.hom Y.hom ≫ X.hom)
    infer_instance

abbrev FlatTest := (flatTest (A := A)).FullSubcategory

/-- The given flat tests have their pullback products. -/
instance flatTest_cartesian : CartesianMonoidalCategory (FlatTest (A := A)) where
  toSemiCartesianMonoidalCategory :=
    { toMonoidalCategory := inferInstanceAs (MonoidalCategory (FlatTest (A := A)))
      isTerminalTensorUnit := .ofUniqueHom (fun X => ObjectProperty.homMk (toUnit X.obj))
        (fun _ _ => by apply ObjectProperty.hom_ext; apply toUnit_unique)
      fst X Y := ObjectProperty.homMk (fst X.obj Y.obj)
      snd X Y := ObjectProperty.homMk (snd X.obj Y.obj)
      fst_def X Y := by apply ObjectProperty.hom_ext; exact fst_def X.obj Y.obj
      snd_def X Y := by apply ObjectProperty.hom_ext; exact snd_def X.obj Y.obj }
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _ (fun f g => ObjectProperty.homMk (CategoryTheory.CartesianMonoidalCategory.lift f.hom g.hom))
      (by intro T f g; apply ObjectProperty.hom_ext; exact lift_fst f.hom g.hom)
      (by intro T f g; apply ObjectProperty.hom_ext; exact lift_snd f.hom g.hom)
      (by aesop_cat)


/-- Spec of the existing finite-generator saturated ring. -/
def projection : Spec (CommRingCat.of (DilatationRing H F ρ π)) ⟶ Base (A := A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (DilatationRing H F ρ π)))

/-- Coordinate flatness derives flatness of the literal structure morphism. -/
theorem projection_flat : Flat (projection H F ρ π) := by
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- Flatness, not a group-center model certificate. -/
def testObject : FlatTest (A := A) :=
  ⟨Over.mk (projection H F ρ π),
    projection_flat H F ρ π⟩

omit [IsDomain A] [IsDedekindDomain A] in
/-- The flat-scheme section theorem supplies the scalar cancellation input. -/
theorem flatSections (X : FlatTest (A := A)) : Module.IsTorsionFree A (globalRing X.obj) := by
  letI : Flat X.obj.hom := X.property
  exact globalRing_isTorsionFree X.obj

attribute [local instance] flatSections

/-- The center divisibility subgroups on flat test schemes. -/
def pointPresheaf : (FlatTest (A := A))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (conditionPoints H F ρ hK π hker (globalRing X.unop.obj))
  map f := GrpCat.ofHom (pointsMap H F ρ hK π hker (globalPullback f.unop.hom))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    ext r
    simp [pointsMap, Point.map, globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Point.ext H F
    ext r
    simp [pointsMap, Point.map, globalPullback] <;> rfl

/-- Exact saturated coordinates and global cancellation derive representation. -/
def schemeRepresented (hπ : π ≠ 0) :
    (pointPresheaf H F ρ hK π hker ⋙ forget GrpCat).RepresentableBy
      (testObject H F ρ π) where
  homEquiv {X} := ((ObjectProperty.fullyFaithfulι (flatTest (A := A))).homEquiv).trans
    ((affineOverHomEquiv (DilatationRing H F ρ π) X.obj).trans
      (pointsEquiv H F ρ hK π hker hπ))
  homEquiv_comp {X Y} f g := by
    apply Subtype.ext
    apply Point.ext H F
    change (affineOverHomEquiv (DilatationRing H F ρ π) _ (f.hom ≫ g.hom)).comp
        (AffineDilatation.comparison A F _ π (generators H F ρ)) =
      (globalPullback f.hom).comp
        ((affineOverHomEquiv (DilatationRing H F ρ π) _ g.hom).comp
          (AffineDilatation.comparison A F _ π (generators H F ρ)))
    exact (congrArg (fun φ : DilatationRing H F ρ π →ₐ[A] globalRing X.obj =>
      φ.comp (AffineDilatation.comparison A F _ π (generators H F ρ)))
        (affineOverHomEquiv_comp (DilatationRing H F ρ π) f.hom g.hom)).trans (by rfl)

/-- Group diagrams on the dilatation in the flat test category. -/
def testGroupObject (hπ : π ≠ 0) : GrpObj (testObject H F ρ π) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F ρ hK π hker)
    (schemeRepresented H F ρ hK π hker hπ)

/-- Monoidal inclusion gives the genuine affine dilatation group over Spec A. -/
def groupObject (hπ : π ≠ 0) :
    GrpObj (Over.mk (projection H F ρ π)) := by
  letI := testGroupObject H F ρ hK π hker hπ
  exact Functor.grpObjObj (F := (flatTest (A := A)).ι) (G := testObject H F ρ π)

open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- The flat-test point law is the center-divisibility subgroup law. -/
def testPointsMulEquiv (hπ : π ≠ 0) (X : FlatTest (A := A)) :
    letI := testGroupObject H F ρ hK π hker hπ
    (X ⟶ testObject H F ρ π) ≃*
      conditionPoints H F ρ hK π hker (globalRing X.obj) := by
  letI := testGroupObject H F ρ hK π hker hπ
  exact
    { toEquiv := (schemeRepresented H F ρ hK π hker hπ).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F ρ hK π hker)
        (schemeRepresented H F ρ hK π hker hπ)).hom.app (op X)).hom.map_mul }

def pointsMulEquiv (hπ : π ≠ 0) (X : FlatTest (A := A)) :
    letI := groupObject H F ρ hK π hker hπ
    (X.obj ⟶ Over.mk (projection H F ρ π)) ≃*
      conditionPoints H F ρ hK π hker (globalRing X.obj) := by
  letI := testGroupObject H F ρ hK π hker hπ
  letI := groupObject H F ρ hK π hker hπ
  exact (Functor.FullyFaithful.homMulEquiv
    (F := (flatTest (A := A)).ι) (ObjectProperty.fullyFaithfulι (flatTest (A := A)))
    (X := X) (M := testObject H F ρ π)).symm.trans
      (testPointsMulEquiv H F ρ hK π hker hπ X)

/-- The coordinate comparison to the flat closure. -/
def comparisonOver :
    Over.mk (projection H F ρ π) ⟶
      Over.mk (flatClosureProjection H F) :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom
      (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ)).toRingHom))
    (by
      let f : CommRingCat.of A ⟶ CommRingCat.of (CoordinateRing H F) :=
        CommRingCat.ofHom (algebraMap A (CoordinateRing H F))
      let g : CommRingCat.of (CoordinateRing H F) ⟶
          CommRingCat.of (DilatationRing H F ρ π) :=
        CommRingCat.ofHom
          (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ)).toRingHom
      have he : f ≫ g = CommRingCat.ofHom (algebraMap A (DilatationRing H F ρ π)) := by
        ext a
        exact (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ)).commutes a
      exact (Spec.map_comp f g).symm.trans
        (congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (DilatationRing H F ρ π) =>
          Spec.map h) he))

def comparisonPointsHom (hπ : π ≠ 0) (X : FlatTest (A := A)) :
    letI := groupObject H F ρ hK π hker hπ
    letI := FlatGroup.groupObject H F
    (X.obj ⟶ Over.mk (projection H F ρ π)) →*
      (X.obj ⟶ Over.mk (flatClosureProjection H F)) := by
  letI := groupObject H F ρ hK π hker hπ
  letI := FlatGroup.groupObject H F
  exact (FlatGroup.schemePointsMulEquiv H F X.obj).symm.toMonoidHom.comp
    ((conditionPoints H F ρ hK π hker (globalRing X.obj)).subtype.comp
      (pointsMulEquiv H F ρ hK π hker hπ X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (hπ : π ≠ 0) (X : FlatTest (A := A))
    (g : X.obj ⟶ Over.mk (projection H F ρ π)) :
    comparisonPointsHom H F ρ hK π hker hπ X g = g ≫ comparisonOver H F ρ π := by
  letI := groupObject H F ρ hK π hker hπ
  letI := FlatGroup.groupObject H F
  apply (FlatGroup.schemePointsMulEquiv H F X.obj).injective
  change (FlatGroup.schemePointsMulEquiv H F X.obj)
    ((FlatGroup.schemePointsMulEquiv H F X.obj).symm
      ((pointsMulEquiv H F ρ hK π hker hπ X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  apply Point.ext H F
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.obj.left (CommRingCat.of (DilatationRing H F ρ π)) g.left).hom
      (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ) r) =
    (globalHomEquiv X.obj.left (CommRingCat.of (CoordinateRing H F))
      (g.left ≫ (comparisonOver H F ρ π).left)).hom r
  exact (congrArg (fun f : CommRingCat.of (CoordinateRing H F) ⟶ globalRing X.obj => f r)
    (globalHomEquiv_spec_comp X.obj.left (CommRingCat.of (CoordinateRing H F))
      (CommRingCat.of (DilatationRing H F ρ π)) g.left
      (CommRingCat.ofHom
        (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F ρ)).toRingHom))).symm

/-- Unit/product flat tests prove group-compatible comparison diagrams. -/
theorem comparison_isMonHom (hπ : π ≠ 0) :
    letI := groupObject H F ρ hK π hker hπ
    letI := FlatGroup.groupObject H F
    IsMonHom (comparisonOver H F ρ π) := by
  letI := groupObject H F ρ hK π hker hπ
  letI := FlatGroup.groupObject H F
  constructor
  · have h := (comparisonPointsHom H F ρ hK π hker hπ (𝟙_ (FlatTest (A := A)))).map_one
    simp only [comparisonPointsHom_eq, Hom.one_def] at h
    change (toUnit (𝟙_ (Over (Base (A := A)))) ≫ η) ≫ comparisonOver H F ρ π =
      toUnit (𝟙_ (Over (Base (A := A)))) ≫ η at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let p : (testObject H F ρ π ⊗ testObject H F ρ π).obj ⟶ Over.mk (projection H F ρ π) :=
      fst (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π))
    let q : (testObject H F ρ π ⊗ testObject H F ρ π).obj ⟶ Over.mk (projection H F ρ π) :=
      snd (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π))
    have h := (comparisonPointsHom H F ρ hK π hker hπ
      (testObject H F ρ π ⊗ testObject H F ρ π)).map_mul p q
    simp only [comparisonPointsHom_eq] at h
    change (fst (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π)) *
        snd (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π))) ≫ comparisonOver H F ρ π =
      (fst (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π)) ≫ comparisonOver H F ρ π) *
        (snd (Over.mk (projection H F ρ π)) (Over.mk (projection H F ρ π)) ≫ comparisonOver H F ρ π) at h
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using h

theorem comparison_inv (hπ : π ≠ 0) :
    letI := groupObject H F ρ hK π hker hπ
    letI := FlatGroup.groupObject H F
    GrpObj.inv ≫ comparisonOver H F ρ π = comparisonOver H F ρ π ≫ GrpObj.inv := by
  letI := groupObject H F ρ hK π hker hπ
  letI := FlatGroup.groupObject H F
  letI := comparison_isMonHom H F ρ hK π hker hπ
  exact GrpObj.inv_hom (comparisonOver H F ρ π)

end DilatationGroup
end LocalDensityMass.NaiveOrthogonal.FlatGroup.LiftableReduction

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- The residue kernel supplies the one-step dilatation group.
No center generator, subgroup law, scalar surjectivity or model is supplied. -/
def integralReductionDilatationGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    GrpObj (Over.mk (NaiveOrthogonal.FlatGroup.LiftableReduction.DilatationGroup.projection
      L.gram F (Algebra.ofId A κ) D.uniformizer)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  exact NaiveOrthogonal.FlatGroup.LiftableReduction.DilatationGroup.groupObject
    L.gram F (Algebra.ofId A κ) D.reduction_surjective D.uniformizer D.reduction_kernel
      D.uniformizer_irreducible.ne_zero

end LocalDensityMass.BasedLattice
