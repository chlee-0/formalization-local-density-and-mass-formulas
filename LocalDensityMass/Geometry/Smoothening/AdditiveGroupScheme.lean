import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.AlgebraicGeometry.AffineSpace

/-! The polynomial additive group represents addition on global sections of each
test scheme. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AdditiveGroupScheme
universe u
variable (A : Type u) [CommRing A]
attribute [local instance] Over.cartesianMonoidalCategory

abbrev Index := ULift.{u} Unit
abbrev Ring := MvPolynomial Index.{u} A
def coordinate : Ring A := MvPolynomial.X (ULift.up ())
abbrev object : Over (NaiveOrthogonal.Base (A := A)) :=
  AffineEtaleReduction.affine (A := A) (Ring A)

variable {A} {T S : Type u} [CommRing T] [Algebra A T]
  [CommRing S] [Algebra A S]

/-- One polynomial coordinate represents each additive scalar. -/
def represented : (Ring A →ₐ[A] T) ≃ Multiplicative T where
  toFun f := Multiplicative.ofAdd (f (coordinate A))
  invFun t := MvPolynomial.aeval fun _ : Index => t.toAdd
  left_inv f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i⟩
    cases i
    simp [coordinate]
  right_inv t := by simp [coordinate]

/-- Scalar maps preserve the additive group, including zero rings. -/
def pointMap (f : T →ₐ[A] S) : Multiplicative T →* Multiplicative S where
  toFun x := Multiplicative.ofAdd (f x.toAdd)
  map_one' := by change f 0 = 0; exact map_zero f
  map_mul' x y := by change f (x.toAdd + y.toAdd) = f x.toAdd + f y.toAdd; exact map_add f _ _

theorem represented_natural (f : T →ₐ[A] S) (g : Ring A →ₐ[A] T) :
    represented (f.comp g) = pointMap f (represented g) := rfl

variable (A)

/-- Addition on global sections is functorial on ALL schemes over A. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := A)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Multiplicative (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (pointMap (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    simp [pointMap, NaiveOrthogonal.globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    simp [pointMap, NaiveOrthogonal.globalPullback] <;> rfl

/-- The same polynomial affine scheme represents this presheaf. -/
def schemeRepresented :
    (pointPresheaf A ⋙ forget GrpCat).RepresentableBy (object A) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring A) X).trans represented
  homEquiv_comp f g := by
    change represented (NaiveOrthogonal.affineOverHomEquiv (Ring A) _ (f ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp, represented_natural]
    rfl

/-- Group object derived from the all-scheme scalar addition. -/
def groupObject : GrpObj (object A) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf A) (schemeRepresented A)

local instance additiveSchemeGroup : GrpObj (object A) := groupObject A

def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := A))) :
    (X ⟶ object A) ≃* Multiplicative (NaiveOrthogonal.globalRing X) where
  toEquiv := (schemeRepresented A).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf A)
    (schemeRepresented A)).hom.app (op X)).hom.map_mul

/-- Both whole categorical product projections evaluate to addition. -/
theorem schemePoints_mul (X : Over (NaiveOrthogonal.Base (A := A)))
    (p q : X ⟶ object A) :
    (schemePointsMulEquiv A X (p * q)).toAdd =
      (schemePointsMulEquiv A X p).toAdd + (schemePointsMulEquiv A X q).toAdd :=
  congrArg Multiplicative.toAdd ((schemePointsMulEquiv A X).map_mul p q)

theorem schemePoints_one (X : Over (NaiveOrthogonal.Base (A := A))) :
    (schemePointsMulEquiv A X 1).toAdd = 0 :=
  congrArg Multiplicative.toAdd ((schemePointsMulEquiv A X).map_one)

theorem schemePoints_inv (X : Over (NaiveOrthogonal.Base (A := A)))
    (p : X ⟶ object A) :
    (schemePointsMulEquiv A X p⁻¹).toAdd = -(schemePointsMulEquiv A X p).toAdd :=
  congrArg Multiplicative.toAdd ((schemePointsMulEquiv A X).map_inv p)

/-- The entire group law is natural on arbitrary receiving scheme tests. -/
theorem schemePoints_comp {X Y : Over (NaiveOrthogonal.Base (A := A))}
    (f : X ⟶ Y) (p : Y ⟶ object A) :
    schemePointsMulEquiv A X (f ≫ p) =
      pointMap (NaiveOrthogonal.globalPullback f) (schemePointsMulEquiv A Y p) :=
  (schemeRepresented A).homEquiv_comp f p

/-- Affine one-space, with its base-projection. -/
abbrev affineLine : Over (NaiveOrthogonal.Base (A := A)) :=
  Over.mk (AffineSpace Index.{u} (NaiveOrthogonal.Base (A := A)) ↘
    NaiveOrthogonal.Base (A := A))

/-- Underlying scheme isomorphism over the base. The group object
on the polynomial spectrum above was constructed separately from addition. -/
def affineLineIso : object A ≅ affineLine A :=
  Over.isoMk (AffineSpace.SpecIso Index.{u} (CommRingCat.of A)).symm
    (AffineSpace.SpecIso_inv_over (n := Index.{u}) (CommRingCat.of A))

theorem projection_smooth : Smooth (object A).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem projection_finiteType : LocallyOfFiniteType (object A).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end LocalDensityMass.AdditiveGroupScheme
