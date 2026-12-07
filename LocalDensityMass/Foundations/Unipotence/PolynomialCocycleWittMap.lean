import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleScheme
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Coordinate maps and both categorical group diagrams for the Witt
pullback. Receiving algebras and scheme tests are arbitrary. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.PolynomialCocycleExtension
open PolynomialCocycleHalving
universe u
variable (k : Type u) [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
variable (f : PairRing (R := k))
variable (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0)
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

variable (A B : LineRing (R := k))
def gaMapCoordinates : AdditiveGroupScheme.Ring k →ₐ[k] AdditiveGroupScheme.Ring k :=
  MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => value A (AdditiveGroupScheme.coordinate k)
def gaMap : AdditiveGroupScheme.object k ⟶ AdditiveGroupScheme.object k :=
  AffineEtaleReduction.affineMap (gaMapCoordinates k A)
def projectionCoordinates : AdditiveGroupScheme.Ring k →ₐ[k] Ring k :=
  MvPolynomial.aeval fun _ : AdditiveGroupScheme.Index => coordinate k false
def projection : object k ⟶ AdditiveGroupScheme.object k :=
  AffineEtaleReduction.affineMap (projectionCoordinates k)
def wittMapCoordinates : WittTwo.Ring k →ₐ[k] Ring k :=
  MvPolynomial.aeval fun i : WittTwo.Index => if i.down = 0 then value A (coordinate k false)
    else coordinate k true + value B (coordinate k false)
def wittMap : object k ⟶ WittTwo.object k :=
  AffineEtaleReduction.affineMap (wittMapCoordinates k A B)

theorem gaMap_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AdditiveGroupScheme.object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ gaMap k A)).toAdd =
      value A (AdditiveGroupScheme.schemePointsMulEquiv k X p).toAdd := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
    (p ≫ AffineEtaleReduction.affineMap (gaMapCoordinates k A)))
      (AdditiveGroupScheme.coordinate k) = _
  rw [ComponentAffine.coordinates_spec_comp]
  simp only [AlgHom.comp_apply,gaMapCoordinates,AdditiveGroupScheme.coordinate,MvPolynomial.aeval_X]
  rw [value_natural]
  rfl

theorem projection_points (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ projection k)).toAdd =
      (schemePointsMulEquiv k f hc hs hl hr X p).first := by
  change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
    (p ≫ AffineEtaleReduction.affineMap (projectionCoordinates k)))
      (AdditiveGroupScheme.coordinate k) = _
  rw [ComponentAffine.coordinates_spec_comp]
  simp only [AlgHom.comp_apply,projectionCoordinates,AdditiveGroupScheme.coordinate,MvPolynomial.aeval_X]
  rfl

theorem wittMap_points (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ object k) :
    WittTwo.schemePointsMulEquiv k X (p ≫ wittMap k A B) =
      ⟨value A (schemePointsMulEquiv k f hc hs hl hr X p).first,
        (schemePointsMulEquiv k f hc hs hl hr X p).second +
          value B (schemePointsMulEquiv k f hc hs hl hr X p).first⟩ := by
  change WittTwo.represented (NaiveOrthogonal.affineOverHomEquiv (WittTwo.Ring k) X
    (p ≫ AffineEtaleReduction.affineMap (wittMapCoordinates k A B))) = _
  rw [ComponentAffine.coordinates_spec_comp]
  ext
  · change ((NaiveOrthogonal.affineOverHomEquiv (Ring k) X p).comp
      (wittMapCoordinates k A B)) (WittTwo.coordinate k 0) = _
    simp only [AlgHom.comp_apply,wittMapCoordinates,WittTwo.coordinate,MvPolynomial.aeval_X,ite_true]
    rw [value_natural]
    rfl
  · change ((NaiveOrthogonal.affineOverHomEquiv (Ring k) X p).comp
      (wittMapCoordinates k A B)) (WittTwo.coordinate k 1) = _
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [AlgHom.comp_apply,wittMapCoordinates,WittTwo.coordinate,MvPolynomial.aeval_X,h10,
      ite_false,map_add,value_natural]
    rfl

theorem gaMap_isMonHom
    (ha : line (MvPolynomial.X 0 + MvPolynomial.X 1 : PairRing (R := k)) A =
      line (MvPolynomial.X 0) A + line (MvPolynomial.X 1) A)
    (h0 : line (0 : LineRing (R := k)) A = 0) : IsMonHom (gaMap k A) := by
  have h1 (X) : (1 : X ⟶ AdditiveGroupScheme.object k) ≫ gaMap k A = 1 := by
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [gaMap_points,AdditiveGroupScheme.schemePoints_one]
    exact value_zero A h0
  have hm (X) (p q : X ⟶ AdditiveGroupScheme.object k) :
      (p*q) ≫ gaMap k A = (p ≫ gaMap k A)*(q ≫ gaMap k A) := by
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [AdditiveGroupScheme.schemePoints_mul,gaMap_points,gaMap_points,gaMap_points,
      AdditiveGroupScheme.schemePoints_mul]
    exact value_add A ha _ _
  constructor
  · simp only [MonObj.one_eq_one]
    exact h1 _
  · simp only [MonObj.mul_eq_mul]
    rw [hm,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

theorem projection_isMonHom :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    IsMonHom (projection k) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  have h1 (X) : (1 : X ⟶ object k) ≫ projection k = 1 := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [projection_points k f hc hs hl hr,schemePoints_one k f hc hs hl hr,AdditiveGroupScheme.schemePoints_one]
    rfl
  have hm (X) (p q : X ⟶ object k) :
      (p*q) ≫ projection k = (p ≫ projection k)*(q ≫ projection k) := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    apply Multiplicative.toAdd.injective
    rw [AdditiveGroupScheme.schemePoints_mul,projection_points k f hc hs hl hr,
      projection_points k f hc hs hl hr,projection_points k f hc hs hl hr,map_mul]
    rfl
  constructor
  · simp only [MonObj.one_eq_one]
    exact h1 _
  · simp only [MonObj.mul_eq_mul]
    rw [hm,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

/-- Entire supplied polynomial equality, evaluated on arbitrary receiving algebras. -/
theorem pairValue_pullback (hf : f = coboundary B + productCocycle A)
    {T : Type u} [CommRing T] [Algebra k T] (x y : T) :
    pairValue f x y = value B (x+y)-value B x-value B y+value A x*value A y := by
  rw [hf]
  change (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then x else y)) _ = _
  rw [map_add]
  exact congrArg₂ (·+·) (pairValue_coboundary B x y) (pairValue_product A x y)

theorem wittMap_isMonHom
    (ha : line (MvPolynomial.X 0 + MvPolynomial.X 1 : PairRing (R := k)) A =
      line (MvPolynomial.X 0) A + line (MvPolynomial.X 1) A)
    (hA0 : line (0 : LineRing (R := k)) A = 0) (hB0 : line (0 : LineRing (R := k)) B = 0)
    (hf : f = coboundary B + productCocycle A) :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    IsMonHom (wittMap k A B) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  have h1 (X) : (1 : X ⟶ object k) ≫ wittMap k A B = 1 := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    apply (WittTwo.schemePointsMulEquiv k X).injective
    rw [wittMap_points k f hc hs hl hr,schemePoints_one k f hc hs hl hr,map_one]
    ext
    · exact value_zero A hA0
    · change 0+value B 0=0
      rw [value_zero B hB0,zero_add]
  have hm (X) (p q : X ⟶ object k) :
      (p*q) ≫ wittMap k A B = (p ≫ wittMap k A B)*(q ≫ wittMap k A B) := by
    letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
    apply (WittTwo.schemePointsMulEquiv k X).injective
    rw [map_mul,wittMap_points k f hc hs hl hr,wittMap_points k f hc hs hl hr,
      wittMap_points k f hc hs hl hr,map_mul]
    ext
    · exact value_add A ha _ _
    · let P := schemePointsMulEquiv k f hc hs hl hr X p
      let Q := schemePointsMulEquiv k f hc hs hl hr X q
      change (P.second+Q.second-pairValue f P.first Q.first)+value B (P.first+Q.first) =
        (P.second+value B P.first)+(Q.second+value B Q.first)-value A P.first*value A Q.first
      rw [pairValue_pullback k f A B hf]
      ring
  constructor
  · simp only [MonObj.one_eq_one]
    exact h1 _
  · simp only [MonObj.mul_eq_mul]
    rw [hm,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]
end LocalDensityMass.PolynomialCocycleExtension
