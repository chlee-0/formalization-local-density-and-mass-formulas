import LocalDensityMass.Foundations.GroupCentres.DescendedCenterGroup
import LocalDensityMass.Geometry.Smoothening.ReductionCenterDilatation
import LocalDensityMass.Foundations.LocalFields.UnramifiedField

/-! Saturated dilatation at the same descended geometric full-family center.
Its integral equations are pulled back from the contraction, not from the
residue-valued evaluation ideal. Point preservation does not imply smoothness. -/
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
local instance fullCoordinateCommRing : CommRing (CoordinateRing H F) := Ideal.Quotient.commRing _
local instance fullBaseCommRing : CommRing (FiberRing H F k) := Algebra.TensorProduct.instCommRing
local instance fullCoordinateModule : Module (CoordinateRing H F) (CoordinateRing H F) := Semiring.toModule
namespace FullDilatation

/-- Integral equations of the contracted geometric center. -/
def integralIdeal : Ideal (CoordinateRing H F) :=
  (descendedIdeal H F k K).comap
    (Algebra.TensorProduct.includeRight : CoordinateRing H F →ₐ[A] FiberRing H F k).toRingHom

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Surjective residue scalars recover exactly the same contracted ideal. -/
theorem integralIdeal_map (hk : Function.Surjective (algebraMap A k)) :
    (integralIdeal H F k K).map
      (Algebra.TensorProduct.includeRight : CoordinateRing H F →ₐ[A] FiberRing H F k).toRingHom =
    descendedIdeal H F k K :=
  Ideal.map_comap_of_surjective _
    (Algebra.TensorProduct.includeRight_surjective (CoordinateRing H F) hk) _

omit [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Noetherianity supplies finite integral center generators. -/
theorem exists_generators : ∃ m : ℕ, ∃ g : Fin m → CoordinateRing H F,
    Ideal.span (Set.range g) = integralIdeal H F k K := by
  letI : IsNoetherianRing (CoordinateRing H F) := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (integralIdeal H F k K))
  exact ⟨m, g, hg⟩

def generatorCount : ℕ := (exists_generators H F k K).choose

def generators : Fin (generatorCount H F k K) → CoordinateRing H F :=
  (exists_generators H F k K).choose_spec.choose

omit [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
theorem generators_span : Ideal.span (Set.range (generators H F k K)) = integralIdeal H F k K :=
  (exists_generators H F k K).choose_spec.choose_spec

variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A))
variable (T : Type*) [CommRing T] [Algebra A T]

/-- Literal reduction into the descended geometric subgroup, over every algebra. -/
def conditionPoints : Subgroup (Point H F T) := by
  letI := LiftableReduction.DilatationGroup.residueAlgebra hk π hker T
  letI := LiftableReduction.DilatationGroup.residueTower hk π hker T
  exact (Descended.points H F k K (T := LiftableReduction.DilatationGroup.Residue π T)).comap
    (Point.mapHom H F (Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))))

/-- The residue subgroup condition is exactly divisibility of its integral equations. -/
theorem mem_conditionPoints (x : Point H F T) :
    x ∈ conditionPoints H F k K hk π hker T ↔
      ∀ r ∈ integralIdeal H F k K, algebraMap A T π ∣ x.coordinates r := by
  letI := LiftableReduction.DilatationGroup.residueAlgebra hk π hker T
  letI := LiftableReduction.DilatationGroup.residueTower hk π hker T
  let q := Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))
  change Descended.Condition H F k K (Point.map H F q x) ↔ _
  constructor
  · intro hx r hr
    have hz := hx (1 ⊗ₜ[A] r) hr
    rw [Descended.scalarPoint_includeRight] at hz
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  · intro hx z hz
    obtain ⟨r, rfl⟩ := Algebra.TensorProduct.includeRight_surjective (CoordinateRing H F) hk z
    change scalarPoint H F k (Point.map H F q x) (1 ⊗ₜ[A] r) = 0
    rw [Descended.scalarPoint_includeRight]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hx r hz))

/-- Derived finite generators retain precisely that geometric subgroup condition. -/
theorem condition_iff_generators (x : Point H F T) :
    x ∈ conditionPoints H F k K hk π hker T ↔
      AffineDilatation.CenterCondition A (CoordinateRing H F) π (generators H F k K) x.coordinates := by
  rw [mem_conditionPoints]
  constructor
  · intro hx j
    exact hx _ (generators_span H F k K ▸ Ideal.subset_span ⟨j, rfl⟩)
  · intro hx r hr
    let q := Ideal.Quotient.mkₐ A (Ideal.span ({algebraMap A T π} : Set T))
    have hz : integralIdeal H F k K ≤ RingHom.ker (q.comp x.coordinates) := by
      rw [← generators_span H F k K]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hx j))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hz hr))

/-- Literal saturated divided-generator coordinates, using the derived family. -/
abbrev Ring := AffineDilatation.Ring A F (CoordinateRing H F) π (generators H F k K)

variable {T} {U : Type*} [CommRing U] [Algebra A U]

def pointsMap (f : T →ₐ[A] U) : conditionPoints H F k K hk π hker T →*
    conditionPoints H F k K hk π hker U where
  toFun x := ⟨Point.map H F f x.val, by
    rw [mem_conditionPoints]
    have hx := (mem_conditionPoints H F k K hk π hker T x.val).mp x.property
    intro r hr
    obtain ⟨b, hb⟩ := hx r hr
    refine ⟨f b, ?_⟩
    change f (x.val.coordinates r) = algebraMap A U π * f b
    rw [← f.commutes π, ← map_mul]
    exact congrArg f hb⟩
  map_one' := Subtype.ext ((Point.mapHom H F f).map_one)
  map_mul' x y := Subtype.ext ((Point.mapHom H F f).map_mul x.val y.val)

/-- Exact saturated representation requires cancellation on the target. -/
def pointsEquiv [Module.IsTorsionFree A T] (hπ : π ≠ 0) :
    (Ring H F k K π →ₐ[A] T) ≃ conditionPoints H F k K hk π hker T where
  toFun f := ⟨⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k K))⟩,
    (condition_iff_generators H F k K hk π hker T _).mpr
      (AffineDilatation.centerCondition_of_factor A F _ π _ f)⟩
  invFun x := AffineDilatation.lift A F _ π (generators H F k K) x.val.coordinates
    ((condition_iff_generators H F k K hk π hker T _).mp x.property)
  left_inv f := AffineDilatation.hom_ext A F _ π (generators H F k K) hπ _ f
    (AffineDilatation.lift_comparison A F _ π _ _ _)
  right_inv x := Subtype.ext (Point.ext H F
    (AffineDilatation.lift_comparison A F _ π _ x.val.coordinates _))

/-- The exact flat-target comparison commutes with every algebra map. -/
theorem pointsEquiv_natural [Module.IsTorsionFree A T] [Module.IsTorsionFree A U]
    (hπ : π ≠ 0) (f : T →ₐ[A] U) (g : Ring H F k K π →ₐ[A] T) :
    pointsEquiv H F k K hk π hker hπ (f.comp g) =
      pointsMap H F k K hk π hker f (pointsEquiv H F k K hk π hker hπ g) := by
  apply Subtype.ext
  apply Point.ext H F
  rfl

section IntegralPoints
variable {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
variable (ρ : O →ₐ[A] K)

omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Every full-family point annihilates these same integral geometric equations. -/
theorem integral_equation_zero (x : Point H F O) {r : CoordinateRing H F}
    (hr : r ∈ integralIdeal H F k K) : ρ (x.coordinates r) = 0 := by
  have h : residueFiberMap H F k K (1 ⊗ₜ[A] r) ∈ ideal H F K := hr
  simp only [residueFiberMap, fiberMap, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply] at h
  have hz := (mem_ideal H F K _).mp h
    ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, ρ, x⟩
  simpa only [evaluation_tmul, one_mul] using hz

omit [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- A principal reduction kernel gives all required divisions internally. -/
theorem integral_centerCondition
    (hρ : RingHom.ker ρ.toRingHom = Ideal.span ({algebraMap A O π} : Set O)) (x : Point H F O) :
    AffineDilatation.CenterCondition A (CoordinateRing H F) π (generators H F k K) x.coordinates := by
  intro j
  apply Ideal.mem_span_singleton.mp
  rw [← hρ]
  exact integral_equation_zero H F k K ρ x (generators_span H F k K ▸ Ideal.subset_span ⟨j, rfl⟩)

/-- The full-center saturated step preserves every specified integral lift uniquely. -/
def integralPointsEquiv [Module.IsTorsionFree A O] (hπ : π ≠ 0)
    (hρ : RingHom.ker ρ.toRingHom = Ideal.span ({algebraMap A O π} : Set O)) :
    (Ring H F k K π →ₐ[A] O) ≃ Point H F O where
  toFun f := ⟨f.comp (AffineDilatation.comparison A F _ π (generators H F k K))⟩
  invFun x := AffineDilatation.lift A F _ π (generators H F k K) x.coordinates
    (integral_centerCondition H F k K π ρ hρ x)
  left_inv f := AffineDilatation.hom_ext A F _ π (generators H F k K) hπ _ f
    (AffineDilatation.lift_comparison A F _ π _ _ _)
  right_inv x := Point.ext H F (AffineDilatation.lift_comparison A F _ π _ x.coordinates _)

/-- Local finite étale consumers derive the kernel and target cancellation. -/
def localEtalePointsEquiv [IsDiscreteValuationRing A] [IsLocalRing O]
    (hπ : Irreducible π) (hz : algebraMap A K π = 0) :
    (Ring H F k K π →ₐ[A] O) ≃ NaiveOrthogonal.Point H O := by
  letI := LocalEtaleResidue.scalarTorsionFree (A := A) (O := O)
  exact (integralPointsEquiv H F k K π ρ hπ.ne_zero
    (LocalEtaleResidue.reduction_kernel π hπ.maximalIdeal_eq hz ρ)).trans
      (Point.naiveEquiv H F).toEquiv
end IntegralPoints

attribute [local instance] Over.cartesianMonoidalCategory
open CartesianMonoidalCategory MonoidalCategory Limits

/-- Spec of the existing finite-generator saturated ring. -/
def projection : Spec (CommRingCat.of (Ring H F k K π)) ⟶ Base (A := A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring H F k K π)))

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Coordinate flatness derives flatness of the literal structure morphism. -/
theorem projection_flat : Flat (projection H F k K π) := by
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

omit [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The internally derived finite family gives finite type. -/
theorem projection_locallyOfFiniteType : LocallyOfFiniteType (projection H F k K π) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

omit [IsFractionRing A F] [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The affine structure morphism is quasi-compact. -/
theorem projection_quasiCompact : QuasiCompact (projection H F k K π) := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (Ring H F k K π))))
  infer_instance

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Existing generic tensor maps, in the finite-coordinate universe. -/
def genericRingEquiv (hπ : π ≠ 0) :
    CoordinateRing H F ⊗[A] F ≃+* Ring H F k K π ⊗[A] F := by
  letI : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _
  letI : CommRing (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.instCommRing
  letI : CommRing (F ⊗[A] Ring H F k K π) := Algebra.TensorProduct.instCommRing
  let left : CoordinateRing H F ⊗[A] F ≃+* F ⊗[A] CoordinateRing H F :=
    (Algebra.TensorProduct.comm A (CoordinateRing H F) F).toRingEquiv
  let middle : F ⊗[A] CoordinateRing H F ≃+* F ⊗[A] Ring H F k K π :=
    (AffineDilatation.genericFiberEquiv A F (CoordinateRing H F) π
      (generators H F k K) hπ).symm.toRingEquiv
  let right : F ⊗[A] Ring H F k K π ≃+* Ring H F k K π ⊗[A] F :=
    (Algebra.TensorProduct.comm A F (Ring H F k K π)).toRingEquiv
  exact left.trans (middle.trans right)

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The generic isomorphism is the literal comparison on pure coordinates. -/
@[simp] theorem genericRingEquiv_tmul (hπ : π ≠ 0) (r : CoordinateRing H F) (f : F) :
    genericRingEquiv H F k K π hπ (r ⊗ₜ[A] f) =
      AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F k K) r ⊗ₜ[A] f := rfl

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Generic Spec comparison, without changing finite generator coordinates. -/
def genericSchemeIso (hπ : π ≠ 0) :
    Limits.pullback (projection H F k K π) (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≅
    Limits.pullback (flatClosureProjection H F) (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  letI : CommRing (Ring H F k K π) := Ideal.Quotient.commRing _
  letI : CommRing (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.instCommRing
  let e : CommRingCat.of (CoordinateRing H F ⊗[A] F) ≅ CommRingCat.of (Ring H F k K π ⊗[A] F) :=
    (genericRingEquiv H F k K π hπ).toCommRingCatIso
  exact pullbackSpecIso A (Ring H F k K π) F ≪≫
    Scheme.Spec.mapIso e.op ≪≫ (pullbackSpecIso A (CoordinateRing H F) F).symm

/-- Flatness, not a group-center model certificate. -/
def testObject : LiftableReduction.DilatationGroup.FlatTest (A := A) :=
  ⟨Over.mk (projection H F k K π),
    projection_flat H F k K π⟩

attribute [local instance] LiftableReduction.DilatationGroup.flatSections

/-- The center divisibility subgroups on flat test schemes. -/
def pointPresheaf : (LiftableReduction.DilatationGroup.FlatTest (A := A))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (conditionPoints H F k K hk π hker (globalRing X.unop.obj))
  map f := GrpCat.ofHom (pointsMap H F k K hk π hker (globalPullback f.unop.hom))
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
    (pointPresheaf H F k K hk π hker ⋙ forget GrpCat).RepresentableBy
      (testObject H F k K π) where
  homEquiv {X} := ((ObjectProperty.fullyFaithfulι (LiftableReduction.DilatationGroup.flatTest (A := A))).homEquiv).trans
    ((affineOverHomEquiv (Ring H F k K π) X.obj).trans
      (pointsEquiv H F k K hk π hker hπ))
  homEquiv_comp {X Y} f g := by
    apply Subtype.ext
    apply Point.ext H F
    change (affineOverHomEquiv (Ring H F k K π) _ (f.hom ≫ g.hom)).comp
        (AffineDilatation.comparison A F _ π (generators H F k K)) =
      (globalPullback f.hom).comp
        ((affineOverHomEquiv (Ring H F k K π) _ g.hom).comp
          (AffineDilatation.comparison A F _ π (generators H F k K)))
    exact (congrArg (fun φ : Ring H F k K π →ₐ[A] globalRing X.obj =>
      φ.comp (AffineDilatation.comparison A F _ π (generators H F k K)))
        (affineOverHomEquiv_comp (Ring H F k K π) f.hom g.hom)).trans (by rfl)

/-- Group diagrams on the dilatation in the flat test category. -/
def testGroupObject (hπ : π ≠ 0) : GrpObj (testObject H F k K π) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F k K hk π hker)
    (schemeRepresented H F k K hk π hker hπ)

/-- Monoidal inclusion gives the genuine affine dilatation group over Spec A. -/
def groupObject (hπ : π ≠ 0) :
    GrpObj (Over.mk (projection H F k K π)) := by
  letI := testGroupObject H F k K hk π hker hπ
  exact Functor.grpObjObj (F := (LiftableReduction.DilatationGroup.flatTest (A := A)).ι) (G := testObject H F k K π)

open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- The flat-test point law is the center-divisibility subgroup law. -/
def testPointsMulEquiv (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := testGroupObject H F k K hk π hker hπ
    (X ⟶ testObject H F k K π) ≃*
      conditionPoints H F k K hk π hker (globalRing X.obj) := by
  letI := testGroupObject H F k K hk π hker hπ
  exact
    { toEquiv := (schemeRepresented H F k K hk π hker hπ).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F k K hk π hker)
        (schemeRepresented H F k K hk π hker hπ)).hom.app (op X)).hom.map_mul }

def pointsMulEquiv (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := groupObject H F k K hk π hker hπ
    (X.obj ⟶ Over.mk (projection H F k K π)) ≃*
      conditionPoints H F k K hk π hker (globalRing X.obj) := by
  letI := testGroupObject H F k K hk π hker hπ
  letI := groupObject H F k K hk π hker hπ
  exact (Functor.FullyFaithful.homMulEquiv
    (F := (LiftableReduction.DilatationGroup.flatTest (A := A)).ι) (ObjectProperty.fullyFaithfulι (LiftableReduction.DilatationGroup.flatTest (A := A)))
    (X := X) (M := testObject H F k K π)).symm.trans
      (testPointsMulEquiv H F k K hk π hker hπ X)

/-- The coordinate comparison to the flat closure. -/
def comparisonOver :
    Over.mk (projection H F k K π) ⟶
      Over.mk (flatClosureProjection H F) :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom
      (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F k K)).toRingHom))
    (by
      change Spec.map (CommRingCat.ofHom
          (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F k K)).toRingHom) ≫
        flatClosureProjection H F = projection H F k K π
      rw [flatClosureProjection, projection, ← Spec.map_comp]
      congr 1)

def comparisonPointsHom (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A)) :
    letI := groupObject H F k K hk π hker hπ
    letI := FlatGroup.groupObject H F
    (X.obj ⟶ Over.mk (projection H F k K π)) →*
      (X.obj ⟶ Over.mk (flatClosureProjection H F)) := by
  letI := groupObject H F k K hk π hker hπ
  letI := FlatGroup.groupObject H F
  exact (FlatGroup.schemePointsMulEquiv H F X.obj).symm.toMonoidHom.comp
    ((conditionPoints H F k K hk π hker (globalRing X.obj)).subtype.comp
      (pointsMulEquiv H F k K hk π hker hπ X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (hπ : π ≠ 0) (X : LiftableReduction.DilatationGroup.FlatTest (A := A))
    (g : X.obj ⟶ Over.mk (projection H F k K π)) :
    comparisonPointsHom H F k K hk π hker hπ X g = g ≫ comparisonOver H F k K π := by
  letI := groupObject H F k K hk π hker hπ
  letI := FlatGroup.groupObject H F
  apply (FlatGroup.schemePointsMulEquiv H F X.obj).injective
  change (FlatGroup.schemePointsMulEquiv H F X.obj)
    ((FlatGroup.schemePointsMulEquiv H F X.obj).symm
      ((pointsMulEquiv H F k K hk π hker hπ X g).val)) = _
  rw [MulEquiv.apply_symm_apply]
  apply Point.ext H F
  apply AlgHom.ext
  intro r
  change (globalHomEquiv X.obj.left (CommRingCat.of (Ring H F k K π)) g.left).hom
      (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F k K) r) =
    (globalHomEquiv X.obj.left (CommRingCat.of (CoordinateRing H F))
      (g.left ≫ (comparisonOver H F k K π).left)).hom r
  exact (congrArg (fun f : CommRingCat.of (CoordinateRing H F) ⟶ globalRing X.obj => f r)
    (globalHomEquiv_spec_comp X.obj.left (CommRingCat.of (CoordinateRing H F))
      (CommRingCat.of (Ring H F k K π)) g.left
      (CommRingCat.ofHom
        (AffineDilatation.comparison A F (CoordinateRing H F) π (generators H F k K)).toRingHom))).symm

/-- Unit/product flat tests prove group-compatible comparison diagrams. -/
theorem comparison_isMonHom (hπ : π ≠ 0) :
    letI := groupObject H F k K hk π hker hπ
    letI := FlatGroup.groupObject H F
    IsMonHom (comparisonOver H F k K π) := by
  letI := groupObject H F k K hk π hker hπ
  letI := FlatGroup.groupObject H F
  constructor
  · have h := (comparisonPointsHom H F k K hk π hker hπ (𝟙_ (LiftableReduction.DilatationGroup.FlatTest (A := A)))).map_one
    simp only [comparisonPointsHom_eq, Hom.one_def] at h
    change (toUnit (𝟙_ (Over (Base (A := A)))) ≫ η) ≫ comparisonOver H F k K π =
      toUnit (𝟙_ (Over (Base (A := A)))) ≫ η at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · let p : (testObject H F k K π ⊗ testObject H F k K π).obj ⟶ Over.mk (projection H F k K π) :=
      fst (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π))
    let q : (testObject H F k K π ⊗ testObject H F k K π).obj ⟶ Over.mk (projection H F k K π) :=
      snd (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π))
    have h := (comparisonPointsHom H F k K hk π hker hπ
      (testObject H F k K π ⊗ testObject H F k K π)).map_mul p q
    simp only [comparisonPointsHom_eq] at h
    change (fst (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π)) *
        snd (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π))) ≫ comparisonOver H F k K π =
      (fst (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π)) ≫ comparisonOver H F k K π) *
        (snd (Over.mk (projection H F k K π)) (Over.mk (projection H F k K π)) ≫ comparisonOver H F k K π) at h
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using h

theorem comparison_inv (hπ : π ≠ 0) :
    letI := groupObject H F k K hk π hker hπ
    letI := FlatGroup.groupObject H F
    GrpObj.inv ≫ comparisonOver H F k K π = comparisonOver H F k K π ≫ GrpObj.inv := by
  letI := groupObject H F k K hk π hker hπ
  letI := FlatGroup.groupObject H F
  letI := comparison_isMonHom H F k K hk π hker hπ
  exact GrpObj.inv_hom (comparisonOver H F k K π)

end FullDilatation
end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction

namespace LocalDensityMass.UnramifiedField
open IsLocalRing NaiveOrthogonal.FlatGroup
universe u
variable (F E : Type u) [Field F] [Field E]
variable [Algebra ℚ_[2] F] [Algebra ℚ_[2] E] [Algebra F E]
variable [IsScalarTower ℚ_[2] F E]
variable [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] E]
local instance fullCenterIntegerAlgebra : Algebra (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerAlgebra F E
local instance fullCenterBaseDVR : IsDiscreteValuationRing (FiniteExtension.Integers F) := (FiniteExtension.integer_facts F).2.1
local instance fullCenterExtensionDVR : IsDiscreteValuationRing (FiniteExtension.Integers E) := (FiniteExtension.integer_facts E).2.1
local instance fullCenterFractionRing : IsFractionRing (FiniteExtension.Integers F) F := FiniteExtension.integer_fractionRing F
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) (FiniteExtension.Integers F))
variable (k K : Type u) [Field k] [Algebra (FiniteExtension.Integers F) k] [Field K] [Algebra (FiniteExtension.Integers F) K]
  [Algebra k K] [IsScalarTower (FiniteExtension.Integers F) k K] [Fintype k] [Algebra.IsAlgebraic k K]

/-- Canonical unramified field integer points are preserved by the same full
geometric-center step. Finiteness, étaleness, locality and cancellation are derived. -/
def fullCenterDilatationMatrixPointsEquiv
    (he : Ideal.ramificationIdx' (maximalIdeal (FiniteExtension.Integers F)) (maximalIdeal (FiniteExtension.Integers E)) = 1)
    (π : (FiniteExtension.Integers F)) (hπ : Irreducible π) (hz : algebraMap (FiniteExtension.Integers F) K π = 0) (ρ : (FiniteExtension.Integers E) →ₐ[(FiniteExtension.Integers F)] K) :
    (EtaleReduction.FullDilatation.Ring H F k K π →ₐ[(FiniteExtension.Integers F)] (FiniteExtension.Integers E)) ≃ NaiveOrthogonal.Point H (FiniteExtension.Integers E) := by
  letI : Module.Finite (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerFinite F E
  letI : Algebra.Etale (FiniteExtension.Integers F) (FiniteExtension.Integers E) := integerEtale_of_index_one F E he
  exact EtaleReduction.FullDilatation.localEtalePointsEquiv H F k K π ρ hπ hz
end LocalDensityMass.UnramifiedField

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}

/-- Residue data construct the full geometric-center dilatation group.
No generators, subgroup laws, scalar surjectivity or model are supplied. -/
def geometricFullCenterDilatationGroup (L : BasedLattice A F n) (D : DyadicBase A κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    letI := Over.cartesianMonoidalCategory (Spec (.of A))
    GrpObj (Over.mk (FullDilatation.projection L.gram F κ (AlgebraicClosure κ) D.uniformizer)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI := Over.cartesianMonoidalCategory (Spec (.of A))
  exact FullDilatation.groupObject L.gram F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
end LocalDensityMass.BasedLattice
