import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleWittMap
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! The categorical pullback of the Witt projection along the
constructed additive polynomial. No extension/pullback/splitting certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.PolynomialCocycleExtension
open PolynomialCocycleHalving
universe u
variable (k : Type u) [CommRing k]
attribute [local instance] Over.cartesianMonoidalCategory
variable (f : PairRing (R := k))
variable (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0)
local instance ownPullbackWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
local instance ownPullbackGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (A B : LineRing (R := k))

include f hc hs hl hr in
theorem square_commutes : projection k ≫ gaMap k A = wittMap k A B ≫ WittTwo.projection k := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k (object k)).injective
  apply Multiplicative.toAdd.injective
  have hp := projection_points k f hc hs hl hr (object k) (𝟙 _)
  have hw := wittMap_points k f hc hs hl hr A B (object k) (𝟙 _)
  simp only [Category.id_comp] at hp hw
  rw [gaMap_points,WittTwo.projection_points,hp,hw]

/-- All-scheme lift, using the whole second coordinate. -/
def pullbackLift (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ AdditiveGroupScheme.object k) (w : X ⟶ WittTwo.object k) : X ⟶ object k := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  exact (schemePointsMulEquiv k f hc hs hl hr X).symm
    ⟨(AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd,
      (WittTwo.schemePointsMulEquiv k X w).second -
        value B (AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd⟩

theorem pullbackLift_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ AdditiveGroupScheme.object k) (w : X ⟶ WittTwo.object k) :
    schemePointsMulEquiv k f hc hs hl hr X (pullbackLift k f hc hs hl hr B X a w) =
      ⟨(AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd,
        (WittTwo.schemePointsMulEquiv k X w).second -
          value B (AdditiveGroupScheme.schemePointsMulEquiv k X a).toAdd⟩ := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  exact (schemePointsMulEquiv k f hc hs hl hr X).apply_symm_apply _

theorem pullbackLift_projection (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ AdditiveGroupScheme.object k) (w : X ⟶ WittTwo.object k) :
    pullbackLift k f hc hs hl hr B X a w ≫ projection k = a := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  rw [projection_points k f hc hs hl hr,pullbackLift_points]

theorem pullbackLift_witt (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ AdditiveGroupScheme.object k) (w : X ⟶ WittTwo.object k)
    (h : a ≫ gaMap k A = w ≫ WittTwo.projection k) :
    pullbackLift k f hc hs hl hr B X a w ≫ wittMap k A B = w := by
  have he := congrArg (fun p => (AdditiveGroupScheme.schemePointsMulEquiv k X p).toAdd) h
  rw [gaMap_points,WittTwo.projection_points] at he
  apply (WittTwo.schemePointsMulEquiv k X).injective
  rw [wittMap_points k f hc hs hl hr,pullbackLift_points]
  ext
  · exact he
  · change _ - _ + _ = _
    ring

theorem pullbackLift_unique (X : Over (NaiveOrthogonal.Base (A := k)))
    (a : X ⟶ AdditiveGroupScheme.object k) (w : X ⟶ WittTwo.object k) (m : X ⟶ object k)
    (ha : m ≫ projection k = a) (hw : m ≫ wittMap k A B = w) :
    m = pullbackLift k f hc hs hl hr B X a w := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : CommGroup (Point f (NaiveOrthogonal.globalRing X)) := Point.group f hc hs hl hr
  have h1 := congrArg (fun p => (AdditiveGroupScheme.schemePointsMulEquiv k X p).toAdd) ha
  rw [projection_points k f hc hs hl hr] at h1
  have h2 := congrArg (fun p => (WittTwo.schemePointsMulEquiv k X p).second) hw
  rw [wittMap_points k f hc hs hl hr] at h2
  apply (schemePointsMulEquiv k f hc hs hl hr X).injective
  rw [pullbackLift_points]
  ext
  · exact h1
  · change _ = _ - _
    change (schemePointsMulEquiv k f hc hs hl hr X m).second +
      value B (schemePointsMulEquiv k f hc hs hl hr X m).first = _ at h2
    rw [h1] at h2
    linear_combination h2

include f hc hs hl hr in
/-- Over-k IsPullback, with unique lifts on every scheme. -/
theorem isPullback : IsPullback (projection k) (wittMap k A B) (gaMap k A) (WittTwo.projection k) := by
  exact IsPullback.of_isLimit (c := Limits.PullbackCone.mk (projection k) (wittMap k A B)
    (square_commutes k f hc hs hl hr A B))
    (Limits.PullbackCone.IsLimit.mk (square_commutes k f hc hs hl hr A B)
    (fun s => pullbackLift k f hc hs hl hr B s.pt s.fst s.snd)
    (fun s => pullbackLift_projection k f hc hs hl hr B s.pt s.fst s.snd)
    (fun s => pullbackLift_witt k f hc hs hl hr A B s.pt s.fst s.snd s.condition)
    (fun s m ha hw => pullbackLift_unique k f hc hs hl hr A B s.pt s.fst s.snd m ha hw))

end LocalDensityMass.PolynomialCocycleExtension

namespace LocalDensityMass.PolynomialCocycleExtension
open PolynomialCocycleHalving
universe u
variable (k : Type u) [Field k] [CharP k 2] [PerfectRing k 2]
attribute [local instance] Over.cartesianMonoidalCategory
/-- Finite Witt roots and cochain produce a scheme
pullback and both group diagrams. No supplied A/B/extension/classification. -/
theorem exists_witt_pullback (f : PairRing (R := k))
    (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0) :
    letI : GrpObj (object k) := groupObject k f hc hs hl hr
    letI : GrpObj (WittTwo.object k) := WittTwo.groupObject k
    letI : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
    ∃ A B : LineRing (R := k),
      f = coboundary B + productCocycle A ∧
      IsMonHom (gaMap k A) ∧ IsMonHom (projection k) ∧ IsMonHom (wittMap k A B) ∧
      IsPullback (projection k) (wittMap k A B) (gaMap k A) (WittTwo.projection k) := by
  letI : GrpObj (object k) := groupObject k f hc hs hl hr
  letI : GrpObj (WittTwo.object k) := WittTwo.groupObject k
  letI : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
  obtain ⟨A,B,ha,hA0,hB0,hf⟩ := exists_witt_pullback_coordinates f hc hs hl hr
  exact ⟨A,B,hf,gaMap_isMonHom k A ha hA0,projection_isMonHom k f hc hs hl hr,
    wittMap_isMonHom k f hc hs hl hr A B ha hA0 hB0 hf,isPullback k f hc hs hl hr A B⟩
end LocalDensityMass.PolynomialCocycleExtension
