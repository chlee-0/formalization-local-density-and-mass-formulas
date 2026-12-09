import LocalDensityMass.Foundations.Unipotence.PolynomialCocyclePoints
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.Tactic.FinCases

/-! The literal polynomial cocycle extension represented on every scheme.
The group is constructed from the whole cocycle equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.PolynomialCocycleExtension
open PolynomialCocycleHalving
universe u
variable (k : Type u) [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
abbrev Index := ULift.{u} Bool
abbrev Ring := MvPolynomial Index.{u} k
def coordinate (i : Bool) : Ring k := MvPolynomial.X (ULift.up i)
abbrev object : Over (NaiveOrthogonal.Base (A := k)) :=
  AffineEtaleReduction.affine (A := k) (Ring k)

variable (f : PairRing (R := k))
variable (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0)

variable {k} {T S : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
def represented : (Ring k →ₐ[k] T) ≃ Point f T where
  toFun f := ⟨f (coordinate k false),f (coordinate k true)⟩
  invFun p := MvPolynomial.aeval fun i : Index => if i.down then p.second else p.first
  left_inv f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i⟩
    cases i <;> simp [coordinate]
  right_inv p := by ext <;> simp [coordinate]

def pointMap (φ : T →ₐ[k] S) :
    letI : CommGroup (Point f T) := Point.group f hc hs hl hr
    letI : CommGroup (Point f S) := Point.group f hc hs hl hr
    Point f T →* Point f S := by
  letI : CommGroup (Point f T) := Point.group f hc hs hl hr
  letI : CommGroup (Point f S) := Point.group f hc hs hl hr
  exact {
  toFun p := ⟨φ p.first,φ p.second⟩
  map_one' := by ext <;> exact map_zero φ
  map_mul' p q := by
    ext
    · exact map_add φ _ _
    · change φ (p.second+q.second-pairValue f p.first q.first) = _
      rw [_root_.map_sub,map_add,pairValue_natural]
      rfl }

theorem represented_natural (φ : T →ₐ[k] S) (g : Ring k →ₐ[k] T) :
    represented f (φ.comp g) = pointMap f hc hs hl hr φ (represented f g) := rfl

variable (k)
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X.unop)) := Point.group f hc hs hl hr
    exact GrpCat.of (Point f (NaiveOrthogonal.globalRing X.unop))
  map {X Y} φ := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X.unop)) := Point.group f hc hs hl hr
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing Y.unop)) := Point.group f hc hs hl hr
    exact GrpCat.ofHom (pointMap f hc hs hl hr (NaiveOrthogonal.globalPullback φ.unop))
  map_id X := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X.unop)) := Point.group f hc hs hl hr
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    ext <;> simp [pointMap,NaiveOrthogonal.globalPullback] <;> rfl
  map_comp {X Y Z} φ ψ := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X.unop)) := Point.group f hc hs hl hr
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing Y.unop)) := Point.group f hc hs hl hr
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing Z.unop)) := Point.group f hc hs hl hr
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    ext <;> simp [pointMap,NaiveOrthogonal.globalPullback] <;> rfl

def schemeRepresented : (pointPresheaf k f hc hs hl hr ⋙ forget GrpCat).RepresentableBy (object k) where
  homEquiv {X} := (NaiveOrthogonal.affineOverHomEquiv (Ring k) X).trans (represented f)
  homEquiv_comp φ g := by
    change represented f (NaiveOrthogonal.affineOverHomEquiv (Ring k) _ (φ ≫ g)) = _
    rw [NaiveOrthogonal.affineOverHomEquiv_comp]
    rfl

def groupObject : GrpObj (object k) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf k f hc hs hl hr) (schemeRepresented k f hc hs hl hr)

def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    (X ⟶ object k) ≃* Point f (NaiveOrthogonal.globalRing X) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  exact {
  toEquiv := (schemeRepresented k f hc hs hl hr).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf k f hc hs hl hr)
    (schemeRepresented k f hc hs hl hr)).hom.app (op X)).hom.map_mul }

/-- The represented group isomorphism preserves the whole unit. -/
theorem schemePoints_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    schemePointsMulEquiv k f hc hs hl hr X 1 = (1 : Point f (NaiveOrthogonal.globalRing X)) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  exact ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf k f hc hs hl hr)
    (schemeRepresented k f hc hs hl hr)).hom.app (op X)).hom.map_one

/-- Commutativity on all scheme tests supplies the categorical law. -/
theorem isCommMonObj :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    IsCommMonObj (object k) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (schemePointsMulEquiv k f hc hs hl hr X).injective
  rw [map_mul,map_mul]
  exact mul_comm _ _

theorem schemePoints_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (φ : X ⟶ Y) (p : Y ⟶ object k) :
    schemePointsMulEquiv k f hc hs hl hr X (φ ≫ p) =
      pointMap f hc hs hl hr (NaiveOrthogonal.globalPullback φ) (schemePointsMulEquiv k f hc hs hl hr Y p) :=
  (schemeRepresented k f hc hs hl hr).homEquiv_comp φ p

theorem projection_smooth : Smooth (object k).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem projection_finiteType : LocallyOfFiniteType (object k).hom := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end LocalDensityMass.PolynomialCocycleExtension
