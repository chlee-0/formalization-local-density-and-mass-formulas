import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The product/quotient obstruction in Milne14.48 for a reduced
exponent-two source. No reducedness/exponent certificate on the quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ProductQuotientWittFactor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] [CharP k 2] [_root_.IsReduced k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
local instance gaSchemeReduced : IsReduced (AdditiveGroupScheme.object k).left :=
  inferInstanceAs (IsReduced (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
local instance gaGammaReduced : _root_.IsReduced (NaiveOrthogonal.globalRing (AdditiveGroupScheme.object k)) := inferInstance

/-- Two is zero on every receiving global ring,including the zero ring. -/
theorem receiving_two_zero (X : Over (NaiveOrthogonal.Base (A := k))) :
    (2 : NaiveOrthogonal.globalRing X) = 0 := by
  let f : k →+* NaiveOrthogonal.globalRing X := algebraMap k (NaiveOrthogonal.globalRing X)
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hc : f ((1 : k)+1) = (1 : NaiveOrthogonal.globalRing X)+1 :=
    (f.map_add 1 1).trans (congrArg₂ (fun a b : NaiveOrthogonal.globalRing X => a+b) f.map_one f.map_one)
  have hc2 : f (2 : k) = (2 : NaiveOrthogonal.globalRing X) := by
    simpa only [one_add_one_eq_two] using hc
  exact hc2.symm.trans ((congrArg f h2).trans f.map_zero)

theorem Ga_square (X : Over (NaiveOrthogonal.Base (A := k))) (a : X ⟶ AdditiveGroupScheme.object k) : a^2 = 1 := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
  apply Multiplicative.toAdd.injective
  rw [pow_two,AdditiveGroupScheme.schemePoints_mul,AdditiveGroupScheme.schemePoints_one,← two_mul,receiving_two_zero,zero_mul]

variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]

def left : G ⟶ G ⊗ AdditiveGroupScheme.object k := lift (𝟙 G) 1

def right : AdditiveGroupScheme.object k ⟶ G ⊗ AdditiveGroupScheme.object k := lift 1 (𝟙 _)

theorem left_isMonHom : IsMonHom (left (k := k) (G := G)) := by
  have h1 (X) : (1 : X ⟶ G) ≫ left = 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [left,MonObj.one_comp,MonObj.comp_one]
    · simp [left,MonObj.one_comp,MonObj.comp_one]
  have hm (X) (a b : X ⟶ G) :
      (a*b) ≫ left = (a ≫ left)*(b ≫ left) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [left,MonObj.mul_comp,MonObj.comp_one]
    · simp [left,MonObj.mul_comp,MonObj.comp_one]
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact h1 _
  · rw [MonObj.mul_eq_mul,hm,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

theorem right_isMonHom : IsMonHom (right (k := k) (G := G)) := by
  have h1 (X) : (1 : X ⟶ (AdditiveGroupScheme.object k)) ≫ right (G := G) = 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [right,MonObj.one_comp,MonObj.comp_one]
    · simp [right,MonObj.one_comp,MonObj.comp_one]
  have hm (X) (a b : X ⟶ (AdditiveGroupScheme.object k)) :
      (a*b) ≫ right (G := G) = (a ≫ right (G := G))*(b ≫ right (G := G)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [right,MonObj.mul_comp,MonObj.comp_one]
    · simp [right,MonObj.mul_comp,MonObj.comp_one]
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact h1 _
  · rw [MonObj.mul_eq_mul,hm,MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]

local instance ownLeft : IsMonHom (left (k := k) (G := G)) := left_isMonHom
local instance ownRight : IsMonHom (right (k := k) (G := G)) := right_isMonHom

/-- Both factor inclusions recover the entire product identity. -/
theorem product_decomposition :
    (fst G (AdditiveGroupScheme.object k) ≫ left) * (snd G (AdditiveGroupScheme.object k) ≫ right) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [left,right,MonObj.mul_comp,MonObj.comp_one]
  · simp [left,right,MonObj.mul_comp,MonObj.comp_one]

variable [_root_.IsReduced (NaiveOrthogonal.globalRing G)]
  (hG : (𝟙 G)^2 = 1)

include hG in
/-- Reducedness is used only on the two factors,never on test schemes. -/
theorem product_first_zero (f : G ⊗ AdditiveGroupScheme.object k ⟶ WittTwo.object k) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) f).first = 0 := by
  have hl : (WittTwo.schemePointsMulEquiv k G (left ≫ f)).first = 0 := by
    apply WittTwo.first_zero_of_square k G
    have h := congrArg (fun p => p ≫ left ≫ f) hG
    simpa only [MonObj.pow_comp,MonObj.one_comp,Category.id_comp] using h
  have hr : (WittTwo.schemePointsMulEquiv k (AdditiveGroupScheme.object k) (right ≫ f)).first = 0 := by
    apply WittTwo.first_zero_of_square k (AdditiveGroupScheme.object k)
    have h := congrArg (fun p => p ≫ right ≫ f) (Ga_square (AdditiveGroupScheme.object k) (𝟙 _))
    simpa only [MonObj.pow_comp,MonObj.one_comp,Category.id_comp] using h
  have he := congrArg (fun p => p ≫ f) (product_decomposition (k := k) (G := G))
  rw [MonObj.mul_comp,Category.id_comp,Category.assoc,Category.assoc] at he
  have hv := congrArg (fun p => (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) p).first) he
  rw [map_mul,WittTwo.schemePoints_comp,WittTwo.schemePoints_comp] at hv
  change NaiveOrthogonal.globalPullback (fst G (AdditiveGroupScheme.object k))
      (WittTwo.schemePointsMulEquiv k G (left ≫ f)).first +
    NaiveOrthogonal.globalPullback (snd G (AdditiveGroupScheme.object k))
      (WittTwo.schemePointsMulEquiv k (AdditiveGroupScheme.object k) (right ≫ f)).first = _ at hv
  simpa only [hl,hr,map_zero,add_zero] using hv.symm

variable {Y : Over (NaiveOrthogonal.Base (A := k))} [GrpObj Y]
  (q : G ⊗ AdditiveGroupScheme.object k ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

include hff in
/-- Faithful flatness of the same pullback gives whole coefficient injection. -/
theorem quotient_coordinate_injective : Function.Injective (NaiveOrthogonal.globalPullback q) := by
  letI : Algebra (NaiveOrthogonal.globalRing Y) (NaiveOrthogonal.globalRing (G ⊗ AdditiveGroupScheme.object k)) :=
    (NaiveOrthogonal.globalPullback q).toRingHom.toAlgebra
  letI : Module.FaithfullyFlat (NaiveOrthogonal.globalRing Y) (NaiveOrthogonal.globalRing (G ⊗ AdditiveGroupScheme.object k)) := hff
  exact FaithfulSMul.algebraMap_injective _ _

include hG hff in
theorem quotient_first_zero (f : Y ⟶ WittTwo.object k) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv k Y f).first = 0 := by
  apply quotient_coordinate_injective q hff
  have h := congrArg (fun p => p.first) (WittTwo.schemePoints_comp k q f)
  change (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) (q ≫ f)).first =
    NaiveOrthogonal.globalPullback q (WittTwo.schemePointsMulEquiv k Y f).first at h
  rw [← h,product_first_zero hG,map_zero]

include hG hff in
/-- Every quotient-to-Witt group map has ONE additive group factor. -/
theorem exists_unique_factor (f : Y ⟶ WittTwo.object k) [IsMonHom f] :
    ∃! g : Y ⟶ AdditiveGroupScheme.object k, IsMonHom g ∧ g ≫ WittTwo.inclusion k = f := by
  have hz := quotient_first_zero hG q hff f
  refine ⟨WittTwo.lift k Y f,⟨WittTwo.lift_isMonHom k Y f hz,(WittTwo.lift_triangle_iff k Y f).mpr hz⟩,?_⟩
  intro g hg
  exact WittTwo.lift_unique k Y f hz g hg.2

include hG hff in
/-- The Ga kernel diagram of a Witt map constructs a group retraction. -/
theorem exists_retract (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i]
    (f : Y ⟶ WittTwo.object k) [IsMonHom f] (hi : i ≫ f = WittTwo.inclusion k) :
    ∃ g : Y ⟶ AdditiveGroupScheme.object k, IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨g,hg,_⟩ := exists_unique_factor hG q hff f
  letI : IsClosedImmersion (WittTwo.inclusion k).left := WittTwo.inclusion_closed k
  letI : Mono (WittTwo.inclusion k) := Over.mono_of_mono_left _
  refine ⟨g,hg.1,?_⟩
  apply (cancel_mono (WittTwo.inclusion k)).mp
  rw [Category.assoc,hg.2,hi,Category.id_comp]
/-- A genuine commuting pushout relation and constructed retraction extend the character.
This helper receives no pushout universal-property or splitting certificate. -/
theorem extend_of_retract {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
    (n : N ⟶ G) (φ : N ⟶ AdditiveGroupScheme.object k)
    (i : AdditiveGroupScheme.object k ⟶ Y) (g : Y ⟶ AdditiveGroupScheme.object k) [IsMonHom g]
    (hr : i ≫ g = 𝟙 _) (hcomm : n ≫ left ≫ q = φ ≫ i) :
    ∃ χ : G ⟶ AdditiveGroupScheme.object k, IsMonHom χ ∧ n ≫ χ = φ := by
  let χ := left ≫ q ≫ g
  refine ⟨χ,inferInstance,?_⟩
  have he : n ≫ χ = (n ≫ left ≫ q) ≫ g := by simp only [χ,Category.assoc]
  rw [he,hcomm,Category.assoc,hr,Category.comp_id]

end LocalDensityMass.ProductQuotientWittFactor
