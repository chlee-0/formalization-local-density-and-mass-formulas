import LocalDensityMass.Geometry.Components.ReflectionAndDickson.NaiveReflection
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Group laws on the naive h scheme, obtained from its represented
presheaf of inverse-matrix isometries. No smooth model is assumed. -/
noncomputable section
open Matrix Module TensorProduct CategoryTheory AlgebraicGeometry Opposite
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable {T : Type*} [CommRing T] [Algebra A T]

def Point.one : Point H T := ⟨1, 1, by simp, by simp, by simp⟩

def Point.mul (x y : Point H T) : Point H T where
  matrix := x.matrix * y.matrix
  inverse := y.inverse * x.inverse
  mul_inverse := by
    calc
      (x.matrix * y.matrix) * (y.inverse * x.inverse) =
        x.matrix * (y.matrix * y.inverse) * x.inverse := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [y.mul_inverse, Matrix.mul_one, x.mul_inverse]
  inverse_mul := by
    calc
      (y.inverse * x.inverse) * (x.matrix * y.matrix) =
        y.inverse * (x.inverse * x.matrix) * y.matrix := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [x.inverse_mul, Matrix.mul_one, y.inverse_mul]
  gram_eq := by
    rw [Matrix.transpose_mul]
    calc
      y.matrix.transpose * x.matrix.transpose * H.map (algebraMap A T) *
          (x.matrix * y.matrix) =
        y.matrix.transpose * (x.matrix.transpose * H.map (algebraMap A T) *
          x.matrix) * y.matrix := by simp only [Matrix.mul_assoc]
      _ = H.map (algebraMap A T) := by rw [x.gram_eq, y.gram_eq]

def Point.inv (x : Point H T) : Point H T where
  matrix := x.inverse
  inverse := x.matrix
  mul_inverse := x.inverse_mul
  inverse_mul := x.mul_inverse
  gram_eq := by
    calc
      x.inverse.transpose * H.map (algebraMap A T) * x.inverse =
        x.inverse.transpose * (x.matrix.transpose * H.map (algebraMap A T) *
          x.matrix) * x.inverse := by rw [x.gram_eq]
      _ = (x.matrix * x.inverse).transpose * H.map (algebraMap A T) *
          (x.matrix * x.inverse) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H.map (algebraMap A T) := by rw [x.mul_inverse]; simp

instance Point.group : Group (Point H T) where
  one := Point.one H
  mul := Point.mul H
  inv := Point.inv H
  mul_assoc x y z := by
    apply Point.ext
    · change (x.matrix * y.matrix) * z.matrix = x.matrix * (y.matrix * z.matrix)
      exact Matrix.mul_assoc ..
    · change z.inverse * (y.inverse * x.inverse) = (z.inverse * y.inverse) * x.inverse
      exact (Matrix.mul_assoc ..).symm
  one_mul x := by
    apply Point.ext
    · change 1 * x.matrix = x.matrix; exact Matrix.one_mul _
    · change x.inverse * 1 = x.inverse; exact Matrix.mul_one _
  mul_one x := by
    apply Point.ext
    · change x.matrix * 1 = x.matrix; exact Matrix.mul_one _
    · change 1 * x.inverse = x.inverse; exact Matrix.one_mul _
  inv_mul_cancel x := by
    apply Point.ext <;> exact x.inverse_mul

@[simp] theorem Point.one_matrix : (1 : Point H T).matrix = 1 := rfl
@[simp] theorem Point.mul_matrix (x y : Point H T) :
    (x * y).matrix = x.matrix * y.matrix := rfl
@[simp] theorem Point.inv_matrix (x : Point H T) : (x⁻¹).matrix = x.inverse := rfl

/-- Arbitrary algebra maps preserve the matrix group law. -/
def Point.mapHom {U : Type*} [CommRing U] [Algebra A U] (φ : T →ₐ[A] U) :
    Point H T →* Point H U where
  toFun := Point.map H φ
  map_one' := by apply Point.ext <;> exact Matrix.map_one φ (map_zero φ) (map_one φ)
  map_mul' x y := by apply Point.ext <;> exact Matrix.map_mul ..

/-- A scalar-algebra equivalence transports the matrix group. -/
def Point.mapEquiv {U : Type*} [CommRing U] [Algebra A U] (φ : T ≃ₐ[A] U) :
    Point H T ≃* Point H U where
  toFun := Point.map H φ.toAlgHom
  invFun := Point.map H φ.symm.toAlgHom
  left_inv x := by apply Point.ext <;> ext j k <;> simp [Point.map]
  right_inv x := by apply Point.ext <;> ext j k <;> simp [Point.map]
  map_mul' := (Point.mapHom H φ.toAlgHom).map_mul

section Coordinates
variable {M : Type*} [AddCommGroup M] [Module T M]
variable (b : Basis (Fin n) T M)

theorem linearEquiv_mul (x y : Point H T) :
    linearEquiv H b (x * y) = linearEquiv H b x * linearEquiv H b y := by
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin b b (x * y).matrix =
    (Matrix.toLin b b x.matrix).comp (Matrix.toLin b b y.matrix)
  rw [Point.mul_matrix, Matrix.toLin_mul b b b]

theorem isometriesEquiv_val (B : LinearMap.BilinForm T M)
    (hB : B.toMatrix b = H.map (algebraMap A T)) (x : Point H T) :
    (isometriesEquiv H b B hB x).val = linearEquiv H b x := rfl
end Coordinates

/-- Global sections turn arbitrary scheme points of an affine scheme into ring maps. -/
def globalHomEquiv (X : Scheme.{u}) (R : CommRingCat.{u}) :
    (X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (op R)).symm.trans (CategoryTheory.opEquiv _ _)

theorem globalHomEquiv_eq (X : Scheme.{u}) (R : CommRingCat.{u}) (f : X ⟶ Spec R) :
    globalHomEquiv X R f = (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
  have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (globalHomEquiv X R f)
  have h' := h.symm
  change globalHomEquiv X R f = (Scheme.ΓSpecIso R).inv ≫
    ((globalHomEquiv X R).symm (globalHomEquiv X R f)).appTop at h'
  simpa only [Equiv.symm_apply_apply] using h'

theorem globalHomEquiv_comp (X Y : Scheme.{u}) (R : CommRingCat.{u})
    (f : X ⟶ Y) (g : Y ⟶ Spec R) :
    globalHomEquiv X R (f ≫ g) = globalHomEquiv Y R g ≫ f.appTop := by
  simp only [globalHomEquiv_eq, Scheme.Hom.comp_appTop, Category.assoc]

theorem globalHomEquiv_spec_comp (X : Scheme.{u}) (R S : CommRingCat.{u})
    (g : X ⟶ Spec S) (φ : R ⟶ S) :
    globalHomEquiv X R (g ≫ Spec.map φ) = φ ≫ globalHomEquiv X S g := by
  rw [globalHomEquiv_eq, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← globalHomEquiv_eq]

abbrev Base := Spec (CommRingCat.of A)
abbrev globalRing (X : Over (Base (A := A))) := Γ(X.left, ⊤)

instance globalAlgebra (X : Over (Base (A := A))) : Algebra A (globalRing X) :=
  (globalHomEquiv X.left (CommRingCat.of A) X.hom).hom.toAlgebra

def globalPullback {X Y : Over (Base (A := A))} (f : X ⟶ Y) :
    globalRing Y →ₐ[A] globalRing X where
  __ := f.left.appTop.hom
  commutes' a := by
    have h := congrArg (fun φ : CommRingCat.of A ⟶ globalRing X => φ a)
      (globalHomEquiv_comp X.left Y.left (CommRingCat.of A) f.left Y.hom)
    rw [Over.w f] at h
    exact h.symm

/-- Scheme points of any affine A-scheme are A-algebra maps from its coordinate ring. -/
def affineOverHomEquiv (C : Type u) [CommRing C] [Algebra A C] (X : Over (Base (A := A))) :
    (X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A C)))) ≃ (C →ₐ[A] globalRing X) where
  toFun f :=
    { __ := (globalHomEquiv X.left (CommRingCat.of C) f.left).hom
      commutes' a := by
        have h := congrArg (fun φ : CommRingCat.of A ⟶ globalRing X => φ a)
          (globalHomEquiv_spec_comp X.left (CommRingCat.of A)
            (CommRingCat.of C) f.left
            (CommRingCat.ofHom (algebraMap A C)))
        rw [show f.left ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) = X.hom
          from Over.w f] at h
        exact h.symm }
  invFun φ := Over.homMk
    ((globalHomEquiv X.left (CommRingCat.of C)).symm
      (CommRingCat.ofHom φ.toRingHom)) (by
      apply (globalHomEquiv X.left (CommRingCat.of A)).injective
      change globalHomEquiv X.left (CommRingCat.of A)
        (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) = _
      rw [globalHomEquiv_spec_comp, Equiv.apply_symm_apply]
      apply CommRingCat.hom_ext
      ext a
      exact φ.commutes a)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply (globalHomEquiv X.left (CommRingCat.of C)).injective
    exact (globalHomEquiv X.left (CommRingCat.of C)).apply_symm_apply _
  right_inv φ := by
    apply AlgHom.ext
    intro x
    exact congrArg (fun ψ : CommRingCat.of C ⟶ globalRing X => ψ x)
      ((globalHomEquiv X.left (CommRingCat.of C)).apply_symm_apply _)

/-- The naive group is the canonical affine instance of the general correspondence. -/
def overHomEquiv (X : Over (Base (A := A))) :
    (X ⟶ Over.mk (projection H)) ≃ (Ring H →ₐ[A] globalRing X) :=
  affineOverHomEquiv (Ring H) X

theorem affineOverHomEquiv_comp (C : Type u) [CommRing C] [Algebra A C]
    {X Y : Over (Base (A := A))} (f : X ⟶ Y)
    (g : Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A C)))) :
    affineOverHomEquiv C X (f ≫ g) =
      (globalPullback f).comp (affineOverHomEquiv C Y g) := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun φ : CommRingCat.of C ⟶ globalRing X => φ x)
    (globalHomEquiv_comp X.left Y.left (CommRingCat.of C) f.left g.left)

theorem overHomEquiv_comp {X Y : Over (Base (A := A))}
    (f : X ⟶ Y) (g : Y ⟶ Over.mk (projection H)) :
    overHomEquiv H X (f ≫ g) = (globalPullback f).comp (overHomEquiv H Y g) :=
  affineOverHomEquiv_comp (Ring H) f g

/-- The inverse-matrix h-isometry presheaf on all schemes over Spec A. -/
def pointPresheaf : (Over (Base (A := A)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point H (globalRing X.unop))
  map f := GrpCat.ofHom (Point.mapHom H (globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext <;> ext j k <;>
      simp [Point.mapHom, Point.map, globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext <;> ext j k <;>
      simp [Point.mapHom, Point.map, globalPullback] <;> rfl

/-- Natural representation on all schemes, not only affine algebra test objects. -/
def schemeRepresented :
    (pointPresheaf H ⋙ forget GrpCat).RepresentableBy (Over.mk (projection H)) where
  homEquiv {X} := (overHomEquiv H X).trans (represented H)
  homEquiv_comp f g := by
    change represented H (overHomEquiv H _ (f ≫ g)) =
      (represented H (overHomEquiv H _ g)).map H (globalPullback f)
    rw [overHomEquiv_comp, represented_natural]

attribute [local instance] Over.cartesianMonoidalCategory

/-- The group object on the represented naive h scheme. -/
def groupObject : GrpObj (Over.mk (projection H)) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf H) (schemeRepresented H)

open scoped CategoryTheory.MonObj

/-- Scheme multiplication, identity and inverse are the literal matrix group laws. -/
def schemePointsMulEquiv (X : Over (Base (A := A))) :
    letI := groupObject H
    (X ⟶ Over.mk (projection H)) ≃* Point H (globalRing X) := by
  letI := groupObject H
  exact
    { toEquiv := (schemeRepresented H).homEquiv
      map_mul' :=
        ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf H)
          (schemeRepresented H)).hom.app (op X)).hom.map_mul }

/-- The affine algebra test object, with its map to Spec A. -/
def affineTest (T : Type u) [CommRing T] [Algebra A T] : Over (Base (A := A)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A T)))

/-- Global sections of an affine test object recover its given A-algebra. -/
def affineGlobalEquiv (T : Type u) [CommRing T] [Algebra A T] :
    globalRing (affineTest (A := A) T) ≃ₐ[A] T where
  __ := CategoryTheory.Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of T))
  commutes' a := by
    have h : globalHomEquiv (Spec (CommRingCat.of T)) (CommRingCat.of A)
        (Spec.map (CommRingCat.ofHom (algebraMap A T))) ≫
        (Scheme.ΓSpecIso (CommRingCat.of T)).hom =
          CommRingCat.ofHom (algebraMap A T) := by
      rw [globalHomEquiv_eq, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of T => φ a) h

/-- Affine scheme points have exactly the matrix group over every A-algebra. -/
def affinePointsMulEquiv (T : Type u) [CommRing T] [Algebra A T] :
    letI := groupObject H
    (affineTest (A := A) T ⟶ Over.mk (projection H)) ≃* Point H T := by
  letI := groupObject H
  exact (schemePointsMulEquiv H _).trans (Point.mapEquiv H (affineGlobalEquiv T))

/-- An algebra point gives its literal affine scheme point over A. -/
def affinePoint {T : Type u} [CommRing T] [Algebra A T] (φ : Ring H →ₐ[A] T) :
    affineTest (A := A) T ⟶ Over.mk (projection H) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Ring H))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact φ.commutes a)

theorem affinePoint_coordinates {T : Type u} [CommRing T] [Algebra A T]
    (φ : Ring H →ₐ[A] T) :
    (affineGlobalEquiv T).toAlgHom.comp (overHomEquiv H _ (affinePoint H φ)) = φ := by
  apply AlgHom.ext
  intro x
  have h : globalHomEquiv (Spec (CommRingCat.of T)) (CommRingCat.of (Ring H))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom = CommRingCat.ofHom φ.toRingHom := by
    rw [globalHomEquiv_eq, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun ψ : CommRingCat.of (Ring H) ⟶ CommRingCat.of T => ψ x) h

/-- Scheme group points recover the algebra-point representation. -/
theorem affinePointsMulEquiv_affinePoint {T : Type u} [CommRing T] [Algebra A T]
    (φ : Ring H →ₐ[A] T) :
    affinePointsMulEquiv H T (affinePoint H φ) = represented H φ := by
  change (represented H (overHomEquiv H _ (affinePoint H φ))).map H
    (affineGlobalEquiv T).toAlgHom = represented H φ
  rw [← represented_natural, affinePoint_coordinates]

end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) {T : Type*} [CommRing T] [Algebra A T]

theorem naiveOrthogonalPoints_mul (x y : NaiveOrthogonal.Point L.gram T) :
    (NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
      (L.tensorPairing (T := T)) L.tensorPairing_matrix (x * y)).val =
    (NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
      (L.tensorPairing (T := T)) L.tensorPairing_matrix x).val *
    (NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
      (L.tensorPairing (T := T)) L.tensorPairing_matrix y).val := by
  simp only [NaiveOrthogonal.isometriesEquiv_val]
  exact NaiveOrthogonal.linearEquiv_mul L.gram (L.tensorBasis (T := T)) x y

/-- The represented matrix group is exactly the h tensor group,
including its multiplication, identity and inverse. -/
def naiveOrthogonalPointsMulEquiv :
    NaiveOrthogonal.Point L.gram T ≃* L.tensorOrthogonalGroup (T := T) where
  toEquiv := NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
    (L.tensorPairing (T := T)) L.tensorPairing_matrix
  map_mul' x y := Subtype.ext (L.naiveOrthogonalPoints_mul x y)

variable [CharZero A] [IsDiscreteValuationRing A]
variable (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- The reflection is involutive in the naive group. -/
theorem reflectionMatrixPoint_mul_self (p : L.TensorReflectionPoint π i hπ T) :
    L.reflectionMatrixPoint π i hπ p * L.reflectionMatrixPoint π i hπ p = 1 := by
  apply NaiveOrthogonal.Point.ext
  · change (L.reflectionMatrixPoint π i hπ p).matrix *
      (L.reflectionMatrixPoint π i hπ p).matrix = 1
    calc
      _ = (L.reflectionMatrixPoint π i hπ p).inverse *
        (L.reflectionMatrixPoint π i hπ p).matrix := by
          rw [L.reflectionMatrixPoint_inverse π i hπ p]
      _ = 1 := (L.reflectionMatrixPoint π i hπ p).inverse_mul
  · change (L.reflectionMatrixPoint π i hπ p).inverse *
      (L.reflectionMatrixPoint π i hπ p).inverse = 1
    calc
      _ = (L.reflectionMatrixPoint π i hπ p).inverse *
        (L.reflectionMatrixPoint π i hπ p).matrix :=
          congrArg (fun M => (L.reflectionMatrixPoint π i hπ p).inverse * M)
            (L.reflectionMatrixPoint_inverse π i hπ p)
      _ = 1 := (L.reflectionMatrixPoint π i hπ p).inverse_mul

end LocalDensityMass.BasedLattice
