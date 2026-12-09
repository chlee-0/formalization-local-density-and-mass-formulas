import LocalDensityMass.Foundations.OrthogonalGroups.FlatOrthogonalClosure
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Group structure on the flat closure. Universal flat coordinate
algebras construct the operations; arbitrary scalar targets remain allowed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal
namespace FlatGroup
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

abbrev CoordinateRing := FlatClosureRing H F
abbrev quotient := FlatClosure.quotientMap A F (Ring H)
def universal : Point H (CoordinateRing H F) := represented H (quotient H F)

section
variable [IsDedekindDomain A]

/-- Universal multiplication descends because the product coordinate algebra is flat. -/
def comultiplication : CoordinateRing H F →ₐ[A]
    CoordinateRing H F ⊗[A] CoordinateRing H F := by
  letI : Module.IsTorsionFree A (CoordinateRing H F ⊗[A] CoordinateRing H F) :=
    FlatClosure.torsionFree_of_flat A
  exact FlatClosure.lift A F (Ring H) (lift H
    ((Point.mapHom H Algebra.TensorProduct.includeLeft (universal H F)) *
      (Point.mapHom H Algebra.TensorProduct.includeRight (universal H F))))

end

def counit : CoordinateRing H F →ₐ[A] A :=
  FlatClosure.lift A F (Ring H) (lift H (1 : Point H A))

def coinverse : CoordinateRing H F →ₐ[A] CoordinateRing H F :=
  FlatClosure.lift A F (Ring H) (lift H (universal H F)⁻¹)

section
variable [IsDedekindDomain A]

@[simp] theorem comultiplication_quotient :
    (comultiplication H F).comp (quotient H F) = lift H
      ((Point.mapHom H Algebra.TensorProduct.includeLeft (universal H F)) *
        (Point.mapHom H Algebra.TensorProduct.includeRight (universal H F))) := by
  letI : Module.IsTorsionFree A (CoordinateRing H F ⊗[A] CoordinateRing H F) :=
    FlatClosure.torsionFree_of_flat A
  exact FlatClosure.lift_quotientMap A F _ _

end

@[simp] theorem counit_quotient :
    (counit H F).comp (quotient H F) = lift H (1 : Point H A) :=
  FlatClosure.lift_quotientMap A F _ _

@[simp] theorem coinverse_quotient :
    (coinverse H F).comp (quotient H F) = lift H (universal H F)⁻¹ :=
  FlatClosure.lift_quotientMap A F _ _

variable (T : Type*) [CommRing T] [Algebra A T]
/-- Algebra points of the closure, with no flatness premise on T. -/
structure Point where
  coordinates : CoordinateRing H F →ₐ[A] T

variable {T}
def Point.naive (x : Point H F T) : NaiveOrthogonal.Point H T :=
  represented H (x.coordinates.comp (quotient H F))

omit [IsDomain A] [IsFractionRing A F] in
theorem Point.naive_injective : Function.Injective (Point.naive H F (T := T)) := by
  intro x y h
  have h' := (represented H).injective h
  have hc : x.coordinates = y.coordinates := by
    ext c
    obtain ⟨r, rfl⟩ := FlatClosure.quotientMap_surjective A F (Ring H) c
    exact congrArg (fun f : Ring H →ₐ[A] T => f r) h'
  cases x; cases y
  cases hc
  rfl

variable {U : Type*} [CommRing U] [Algebra A U]
def Point.map (φ : T →ₐ[A] U) (x : Point H F T) : Point H F U :=
  ⟨φ.comp x.coordinates⟩

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem Point.naive_map (φ : T →ₐ[A] U) (x : Point H F T) :
    (Point.map H F φ x).naive H F =
      NaiveOrthogonal.Point.mapHom H φ (x.naive H F) := by
  change represented H ((φ.comp x.coordinates).comp (quotient H F)) = _
  rw [AlgHom.comp_assoc, represented_natural]
  rfl

def Point.one : Point H F T := ⟨(Algebra.ofId A T).comp (counit H F)⟩

section
variable [IsDedekindDomain A]

def Point.mul (x y : Point H F T) : Point H F T :=
  ⟨(Algebra.TensorProduct.lift x.coordinates y.coordinates (fun _ _ => Commute.all _ _)).comp
    (comultiplication H F)⟩

end

def Point.inv (x : Point H F T) : Point H F T :=
  ⟨x.coordinates.comp (coinverse H F)⟩

@[simp] theorem Point.naive_one : (Point.one H F (T := T)).naive H F = 1 := by
  change represented H (((Algebra.ofId A T).comp (counit H F)).comp (quotient H F)) = _
  rw [AlgHom.comp_assoc, counit_quotient, represented_natural, represented_lift]
  exact (NaiveOrthogonal.Point.mapHom H (Algebra.ofId A T)).map_one

@[simp] theorem Point.naive_inv (x : Point H F T) :
    (Point.inv H F x).naive H F = (x.naive H F)⁻¹ := by
  change represented H ((x.coordinates.comp (coinverse H F)).comp (quotient H F)) = _
  rw [AlgHom.comp_assoc, coinverse_quotient, represented_natural, represented_lift]
  change NaiveOrthogonal.Point.mapHom H x.coordinates (universal H F)⁻¹ = _
  rw [map_inv]
  congr 1

variable [IsDedekindDomain A]

@[simp] theorem Point.naive_mul (x y : Point H F T) :
    (Point.mul H F x y).naive H F = x.naive H F * y.naive H F := by
  let φ := Algebra.TensorProduct.lift x.coordinates y.coordinates
    (fun _ _ => Commute.all _ _)
  change represented H ((φ.comp (comultiplication H F)).comp (quotient H F)) = _
  rw [AlgHom.comp_assoc, comultiplication_quotient, represented_natural, represented_lift]
  change NaiveOrthogonal.Point.mapHom H φ (_ * _) = _
  rw [map_mul]
  congr 1
  · change (NaiveOrthogonal.Point.map H φ
      (NaiveOrthogonal.Point.map H Algebra.TensorProduct.includeLeft (universal H F))) = _
    unfold universal
    rw [← represented_natural, ← represented_natural]
    apply (represented H).congr_arg
    ext r
    simp [φ]
  · change (NaiveOrthogonal.Point.map H φ
      (NaiveOrthogonal.Point.map H Algebra.TensorProduct.includeRight (universal H F))) = _
    unfold universal
    rw [← represented_natural, ← represented_natural]
    apply (represented H).congr_arg
    ext r
    simp [φ]

instance Point.group : Group (Point H F T) where
  one := Point.one H F
  mul := Point.mul H F
  inv := Point.inv H F
  mul_assoc x y z := Point.naive_injective H F (by
    change (Point.mul H F (Point.mul H F x y) z).naive H F =
      (Point.mul H F x (Point.mul H F y z)).naive H F
    simp only [Point.naive_mul]; exact mul_assoc ..)
  one_mul x := Point.naive_injective H F (by
    change (Point.mul H F (Point.one H F) x).naive H F = x.naive H F
    simp only [Point.naive_mul, Point.naive_one, one_mul])
  mul_one x := Point.naive_injective H F (by
    change (Point.mul H F x (Point.one H F)).naive H F = x.naive H F
    simp only [Point.naive_mul, Point.naive_one, mul_one])
  inv_mul_cancel x := Point.naive_injective H F (by
    change (Point.mul H F (Point.inv H F x) x).naive H F = (Point.one H F).naive H F
    simp only [Point.naive_mul, Point.naive_inv, Point.naive_one, inv_mul_cancel])

/-- Closed-subgroup comparison on every scalar algebra. -/
def Point.naiveHom : Point H F T →* NaiveOrthogonal.Point H T where
  toFun := Point.naive H F
  map_one' := Point.naive_one H F
  map_mul' := Point.naive_mul H F

/-- Arbitrary algebra maps preserve the closure's group law. -/
def Point.mapHom (φ : T →ₐ[A] U) : Point H F T →* Point H F U where
  toFun := Point.map H F φ
  map_one' := Point.naive_injective H F (by
    rw [Point.naive_map]
    change NaiveOrthogonal.Point.mapHom H φ ((Point.naiveHom H F) 1) = (Point.naiveHom H F) 1
    rw [map_one, map_one, map_one])
  map_mul' x y := Point.naive_injective H F (by
    rw [Point.naive_map]
    change NaiveOrthogonal.Point.mapHom H φ ((Point.naiveHom H F) (x*y)) =
      (Point.naiveHom H F) (Point.map H F φ x * Point.map H F φ y)
    rw [map_mul, map_mul, map_mul]
    rfl)


omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
@[ext] theorem Point.ext {x y : Point H F T} (h : x.coordinates = y.coordinates) : x = y := by
  cases x; cases y; cases h; rfl

def pointsEquiv : (CoordinateRing H F →ₐ[A] T) ≃ Point H F T where
  toFun := Point.mk
  invFun := Point.coordinates
  left_inv _ := rfl
  right_inv x := by cases x; rfl

/-- Over torsion-free algebras the closed-group comparison is a group equivalence. -/
def Point.naiveEquiv [Module.IsTorsionFree A T] : Point H F T ≃* NaiveOrthogonal.Point H T where
  toEquiv := (pointsEquiv H F).symm.trans (flatClosureRepresented H F)
  map_mul' := Point.naive_mul H F

def Point.mapEquiv (φ : T ≃ₐ[A] U) : Point H F T ≃* Point H F U where
  toFun := Point.map H F φ.toAlgHom
  invFun := Point.map H F φ.symm.toAlgHom
  left_inv x := by apply Point.ext; ext c; exact φ.symm_apply_apply _
  right_inv x := by apply Point.ext; ext c; exact φ.apply_symm_apply _
  map_mul' := (Point.mapHom H F φ.toAlgHom).map_mul

/-- Genuine group-valued functor on all schemes over A. -/
def pointPresheaf : (Over (Base (A := A)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point H F (globalRing X.unop))
  map f := GrpCat.ofHom (Point.mapHom H F (globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext
    ext c
    simp [Point.mapHom, Point.map, globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext
    ext c
    simp [Point.mapHom, Point.map, globalPullback] <;> rfl

/-- Natural representation uses the affine closure on every scheme. -/
def schemeRepresented :
    (pointPresheaf H F ⋙ forget GrpCat).RepresentableBy (Over.mk (flatClosureProjection H F)) where
  homEquiv {X} := (affineOverHomEquiv (CoordinateRing H F) X).trans (pointsEquiv H F)
  homEquiv_comp f g := by
    apply Point.ext
    exact affineOverHomEquiv_comp (CoordinateRing H F) f g

attribute [local instance] Over.cartesianMonoidalCategory

/-- All multiplication, identity and inverse diagrams on the literal closure. -/
def groupObject : GrpObj (Over.mk (flatClosureProjection H F)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H F) (schemeRepresented H F)

open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory
open MonoidalCategory

def schemePointsMulEquiv (X : Over (Base (A := A))) :
    letI := groupObject H F
    (X ⟶ Over.mk (flatClosureProjection H F)) ≃* Point H F (globalRing X) := by
  letI := groupObject H F
  exact
    { toEquiv := (schemeRepresented H F).homEquiv
      map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H F)
        (schemeRepresented H F)).hom.app (op X)).hom.map_mul }

/-- Affine points recover exactly the closure algebra point group over every algebra. -/
def affinePointsMulEquiv (T : Type u) [CommRing T] [Algebra A T] :
    letI := groupObject H F
    (affineTest (A := A) T ⟶ Over.mk (flatClosureProjection H F)) ≃* Point H F T := by
  letI := groupObject H F
  exact (schemePointsMulEquiv H F _).trans (Point.mapEquiv H F (affineGlobalEquiv T))

/-- The literal closed immersion as a morphism over A. -/
def comparison : Over.mk (flatClosureProjection H F) ⟶ Over.mk (projection H) :=
  Over.homMk (flatClosureComparison H F) (flatClosureComparison_over H F)


omit [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F] in
/-- The scheme comparison is literally precomposition with the coordinate quotient. -/
theorem comparison_coordinates (X : Over (Base (A := A)))
    (g : X ⟶ Over.mk (flatClosureProjection H F)) :
    overHomEquiv H X (g ≫ comparison H F) =
      (affineOverHomEquiv (CoordinateRing H F) X g).comp (quotient H F) := by
  apply AlgHom.ext
  intro r
  exact congrArg (fun φ : CommRingCat.of (Ring H) ⟶ globalRing X => φ r)
    (globalHomEquiv_spec_comp X.left (CommRingCat.of (Ring H))
      (CommRingCat.of (CoordinateRing H F)) g.left
      (CommRingCat.ofHom (quotient H F).toRingHom))

def comparisonPointsHom (X : Over (Base (A := A))) :
    letI := groupObject H F
    letI := NaiveOrthogonal.groupObject H
    (X ⟶ Over.mk (flatClosureProjection H F)) →* (X ⟶ Over.mk (projection H)) := by
  letI := groupObject H F
  letI := NaiveOrthogonal.groupObject H
  exact ((NaiveOrthogonal.schemePointsMulEquiv H X).symm.toMonoidHom).comp
    ((Point.naiveHom H F).comp (schemePointsMulEquiv H F X).toMonoidHom)

@[simp] theorem comparisonPointsHom_eq (X : Over (Base (A := A)))
    (g : X ⟶ Over.mk (flatClosureProjection H F)) :
    comparisonPointsHom H F X g = g ≫ comparison H F := by
  letI := groupObject H F
  letI := NaiveOrthogonal.groupObject H
  apply (NaiveOrthogonal.schemePointsMulEquiv H X).injective
  change (NaiveOrthogonal.schemePointsMulEquiv H X)
    ((NaiveOrthogonal.schemePointsMulEquiv H X).symm
      ((Point.naiveHom H F) ((schemePointsMulEquiv H F X) g))) = _
  rw [MulEquiv.apply_symm_apply]
  change (pointsEquiv H F (affineOverHomEquiv (CoordinateRing H F) X g)).naive H F =
    represented H (overHomEquiv H X (g ≫ comparison H F))
  rw [comparison_coordinates]
  rfl

/-- The closed immersion preserves the constructed multiplication and identity. -/
theorem comparison_isMonHom :
    letI := groupObject H F
    letI := NaiveOrthogonal.groupObject H
    IsMonHom (comparison H F) := by
  letI := groupObject H F
  letI := NaiveOrthogonal.groupObject H
  constructor
  · have h := (comparisonPointsHom H F (𝟙_ (Over (Base (A := A))))).map_one
    simp only [comparisonPointsHom_eq, Hom.one_def] at h
    simpa only [toUnit_unit, Category.id_comp] using h
  · have h := (comparisonPointsHom H F
      (Over.mk (flatClosureProjection H F) ⊗ Over.mk (flatClosureProjection H F))).map_mul
      (fst _ _) (snd _ _)
    simpa only [comparisonPointsHom_eq, Hom.mul_def, lift_fst_snd,
      Category.id_comp, lift_fst_comp_snd_comp] using h

theorem comparison_inv :
    letI := groupObject H F
    letI := NaiveOrthogonal.groupObject H
    GrpObj.inv ≫ comparison H F = comparison H F ≫ GrpObj.inv := by
  letI := groupObject H F
  letI := NaiveOrthogonal.groupObject H
  letI := comparison_isMonHom H F
  exact GrpObj.inv_hom (comparison H F)

end FlatGroup
end LocalDensityMass.NaiveOrthogonal



namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)
variable {T : Type*} [CommRing T] [Algebra A T]

/-- A normalized reflection point of the closure group. -/
def reflectionFlatPoint (p : L.TensorReflectionPoint π i hπ T) :
    NaiveOrthogonal.FlatGroup.Point L.gram F T :=
  ⟨((L.reflectionOpenRepresented π i hπ T).symm p).comp
    (L.reflectionFlatClosureCoordinateHom π i hπ)⟩

/-- The closed-group comparison gives exactly the prior h reflection. -/
theorem reflectionFlatPoint_naive (p : L.TensorReflectionPoint π i hπ T) :
    NaiveOrthogonal.FlatGroup.Point.naiveHom L.gram F
      (L.reflectionFlatPoint π i hπ p) = L.reflectionMatrixPoint π i hπ p := by
  let f := (L.reflectionOpenRepresented π i hπ T).symm p
  have hc : (f.comp (L.reflectionFlatClosureCoordinateHom π i hπ)).comp
      (NaiveOrthogonal.FlatGroup.quotient L.gram F) = L.reflectionPointHom π i hπ p := by
    apply L.naiveOrthogonalRepresented.injective
    rw [L.reflectionFlatClosureCoordinateHom_action, Equiv.apply_symm_apply,
      L.reflectionPointHom_agrees]
  change NaiveOrthogonal.represented L.gram
    ((f.comp (L.reflectionFlatClosureCoordinateHom π i hπ)).comp
      (NaiveOrthogonal.FlatGroup.quotient L.gram F)) = _
  rw [hc, reflectionPointHom, NaiveOrthogonal.represented_lift]

theorem reflectionFlatPoint_mul_self (p : L.TensorReflectionPoint π i hπ T) :
    L.reflectionFlatPoint π i hπ p * L.reflectionFlatPoint π i hπ p = 1 := by
  apply NaiveOrthogonal.FlatGroup.Point.naive_injective L.gram F
  change NaiveOrthogonal.FlatGroup.Point.naiveHom L.gram F
    (L.reflectionFlatPoint π i hπ p * L.reflectionFlatPoint π i hπ p) =
    NaiveOrthogonal.FlatGroup.Point.naiveHom L.gram F 1
  rw [map_mul, L.reflectionFlatPoint_naive, map_one, L.reflectionMatrixPoint_mul_self]

end LocalDensityMass.BasedLattice
