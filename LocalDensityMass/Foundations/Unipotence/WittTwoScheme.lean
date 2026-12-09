import LocalDensityMass.Foundations.Unipotence.WittTwoPoints
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.Tactic.FinCases

/-! The affine polynomial Witt extension, represented on all schemes.
No truncated-Witt ring/scheme isomorphism or extension classification
is asserted by this two-coordinate construction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.WittTwo
universe u
variable (k : Type u) [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
abbrev Index := ULift.{u} (Fin 2)
abbrev Ring := MvPolynomial Index.{u} k
def coordinate (i : Fin 2) : Ring k := MvPolynomial.X (ULift.up i)
abbrev object : Over (NaiveOrthogonal.Base (A := k)) :=
  AffineEtaleReduction.affine (A := k) (Ring k)

variable {k} {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
def represented : (Ring k →ₐ[k] T) ≃ Point T where
  toFun f := ⟨f (coordinate k 0),f (coordinate k 1)⟩
  invFun p := MvPolynomial.aeval fun i : Index => if i.down = 0 then p.first else p.second
  left_inv f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i⟩
    fin_cases i <;> simp [coordinate]
  right_inv p := by ext <;> simp [coordinate]

def pointMap (f : T →ₐ[k] S) : Point T →* Point S := Point.map f.toRingHom

theorem represented_natural (f : T →ₐ[k] S) (g : Ring k →ₐ[k] T) :
    represented (f.comp g) = pointMap f (represented g) := rfl

variable (k)
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point (NaiveOrthogonal.globalRing X.unop))
  map f := GrpCat.ofHom (pointMap (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    ext <;> simp [pointMap,Point.map,NaiveOrthogonal.globalPullback] <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    ext <;> simp [pointMap,Point.map,NaiveOrthogonal.globalPullback] <;> rfl

def schemeRepresented : (pointPresheaf k ⋙ forget GrpCat).RepresentableBy (object k) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring k) X).trans represented
  homEquiv_comp f g := by
    change represented (NaiveOrthogonal.affineOverHomEquiv (Ring k) _ (f ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,represented_natural]
    rfl

def groupObject : GrpObj (object k) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf k) (schemeRepresented k)
local instance ownGroup : GrpObj (object k) := groupObject k

def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ object k) ≃* Point (NaiveOrthogonal.globalRing X) where
  toEquiv := (schemeRepresented k).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf k)
    (schemeRepresented k)).hom.app (op X)).hom.map_mul

/-- Commutativity on all scheme tests supplies the categorical law. -/
theorem isCommMonObj : IsCommMonObj (object k) := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (schemePointsMulEquiv k X).injective
  rw [map_mul,map_mul,mul_comm]

theorem schemePoints_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ object k) :
    schemePointsMulEquiv k X (f ≫ p) =
      pointMap (NaiveOrthogonal.globalPullback f) (schemePointsMulEquiv k Y p) :=
  (schemeRepresented k).homEquiv_comp f p

theorem projection_smooth : Smooth (object k).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem projection_finiteType : LocallyOfFiniteType (object k).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

include k
/-- The coefficient equation retains zero/nonreduced/nonflat receiving algebras. -/
theorem two_zero [CharP k 2] (U : Type u) [CommRing U] [Algebra k U] : (2 : U) = 0 := by
  have h := congrArg (algebraMap k U) (CharP.ofNat_eq_zero k 2)
  simpa only [map_ofNat,map_zero] using h

/-- Entire square point law on any receiving scheme, not only field-valued tests. -/
theorem schemePoints_square [CharP k 2] (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ object k) : schemePointsMulEquiv k X (p^2) =
      ⟨0,(schemePointsMulEquiv k X p).first^2⟩ := by
  rw [map_pow,Point.square _ (two_zero k (NaiveOrthogonal.globalRing X))]

end LocalDensityMass.WittTwo
