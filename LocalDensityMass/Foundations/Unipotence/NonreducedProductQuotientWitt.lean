import LocalDensityMass.Foundations.Unipotence.WittTwoDiagonalObstruction
import LocalDensityMass.Foundations.Unipotence.ProductQuotientWittFactor

/-! Product and faithfully flat quotient propagation of the Witt
obstruction. No reducedness or exponent condition on G or on the quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.NonreducedProductQuotientWitt
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
local instance nonreducedProductGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance nonreducedProductWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
local instance nonreducedProductGaSchemeReduced : IsReduced (AdditiveGroupScheme.object k).left :=
  inferInstanceAs (IsReduced (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
local instance nonreducedProductGaGammaReduced : _root_.IsReduced
    (NaiveOrthogonal.globalRing (AdditiveGroupScheme.object k)) := inferInstance
variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
local instance nonreducedProductLeft : IsMonHom (ProductQuotientWittFactor.left (k := k) (G := G)) :=
  ProductQuotientWittFactor.left_isMonHom
local instance nonreducedProductRight : IsMonHom (ProductQuotientWittFactor.right (k := k) (G := G)) :=
  ProductQuotientWittFactor.right_isMonHom

theorem product_first_zero
    (hG : ∀ (p : G ⟶ WittTwo.object k) [IsMonHom p], (WittTwo.schemePointsMulEquiv k G p).first = 0)
    (f : G ⊗ AdditiveGroupScheme.object k ⟶ WittTwo.object k) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) f).first = 0 := by
  have hl := hG (ProductQuotientWittFactor.left ≫ f)
  have hr : (WittTwo.schemePointsMulEquiv k (AdditiveGroupScheme.object k)
      (ProductQuotientWittFactor.right ≫ f)).first = 0 := by
    apply WittTwo.first_zero_of_square k (AdditiveGroupScheme.object k)
    have h := congrArg (fun p => p ≫ ProductQuotientWittFactor.right (G := G) ≫ f)
      (ProductQuotientWittFactor.Ga_square (AdditiveGroupScheme.object k) (𝟙 _))
    simpa only [MonObj.pow_comp,MonObj.one_comp,Category.id_comp] using h
  have he := congrArg (fun p => p ≫ f) (ProductQuotientWittFactor.product_decomposition (k := k) (G := G))
  rw [MonObj.mul_comp,Category.id_comp,Category.assoc,Category.assoc] at he
  have hv := congrArg (fun p => (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) p).first) he
  rw [map_mul,WittTwo.schemePoints_comp,WittTwo.schemePoints_comp] at hv
  change NaiveOrthogonal.globalPullback (fst G (AdditiveGroupScheme.object k))
      (WittTwo.schemePointsMulEquiv k G (ProductQuotientWittFactor.left ≫ f)).first +
    NaiveOrthogonal.globalPullback (snd G (AdditiveGroupScheme.object k))
      (WittTwo.schemePointsMulEquiv k (AdditiveGroupScheme.object k) (ProductQuotientWittFactor.right ≫ f)).first = _ at hv
  simpa only [hl,hr,map_zero,add_zero] using hv.symm

variable {Y : Over (NaiveOrthogonal.Base (A := k))} [GrpObj Y]
  (q : G ⊗ AdditiveGroupScheme.object k ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

include hff in
theorem coordinate_injective : Function.Injective (NaiveOrthogonal.globalPullback q) := by
  letI : Algebra (NaiveOrthogonal.globalRing Y) (NaiveOrthogonal.globalRing (G ⊗ AdditiveGroupScheme.object k)) :=
    (NaiveOrthogonal.globalPullback q).toRingHom.toAlgebra
  letI : Module.FaithfullyFlat (NaiveOrthogonal.globalRing Y) (NaiveOrthogonal.globalRing (G ⊗ AdditiveGroupScheme.object k)) := hff
  exact FaithfulSMul.algebraMap_injective _ _

include hff in
theorem quotient_first_zero
    (hG : ∀ (p : G ⟶ WittTwo.object k) [IsMonHom p], (WittTwo.schemePointsMulEquiv k G p).first = 0)
    (f : Y ⟶ WittTwo.object k) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv k Y f).first = 0 := by
  apply coordinate_injective q hff
  have h := congrArg (fun p => p.first) (WittTwo.schemePoints_comp k q f)
  change (WittTwo.schemePointsMulEquiv k (G ⊗ AdditiveGroupScheme.object k) (q ≫ f)).first =
    NaiveOrthogonal.globalPullback q (WittTwo.schemePointsMulEquiv k Y f).first at h
  rw [← h,product_first_zero hG,map_zero]

include hff in
theorem exists_unique_factor
    (hG : ∀ (p : G ⟶ WittTwo.object k) [IsMonHom p], (WittTwo.schemePointsMulEquiv k G p).first = 0)
    (f : Y ⟶ WittTwo.object k) [IsMonHom f] :
    ∃! g : Y ⟶ AdditiveGroupScheme.object k, IsMonHom g ∧ g ≫ WittTwo.inclusion k = f := by
  have hz := quotient_first_zero q hff hG f
  refine ⟨WittTwo.lift k Y f,⟨WittTwo.lift_isMonHom k Y f hz,(WittTwo.lift_triangle_iff k Y f).mpr hz⟩,?_⟩
  intro g hg
  exact WittTwo.lift_unique k Y f hz g hg.2

include hff in
theorem exists_retract
    (hG : ∀ (p : G ⟶ WittTwo.object k) [IsMonHom p], (WittTwo.schemePointsMulEquiv k G p).first = 0)
    (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i]
    (f : Y ⟶ WittTwo.object k) [IsMonHom f] (hi : i ≫ f = WittTwo.inclusion k) :
    ∃ g : Y ⟶ AdditiveGroupScheme.object k, IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨g,hg,_⟩ := exists_unique_factor q hff hG f
  letI : IsClosedImmersion (WittTwo.inclusion k).left := WittTwo.inclusion_closed k
  letI : Mono (WittTwo.inclusion k) := Over.mono_of_mono_left _
  refine ⟨g,hg.1,?_⟩
  apply (cancel_mono (WittTwo.inclusion k)).mp
  rw [Category.assoc,hg.2,hi,Category.id_comp]

/-- The commuting relation and constructed group retraction extend the
character. Unlike the earlier formulation,this has no Reduced Gamma(G) binder. -/
theorem extend_of_retract {M : Over (NaiveOrthogonal.Base (A := k))} [GrpObj M]
    (n : M ⟶ G) (φ : M ⟶ AdditiveGroupScheme.object k)
    (i : AdditiveGroupScheme.object k ⟶ Y) (g : Y ⟶ AdditiveGroupScheme.object k) [IsMonHom g]
    (hr : i ≫ g = 𝟙 _) (hcomm : n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ i) :
    ∃ χ : G ⟶ AdditiveGroupScheme.object k, IsMonHom χ ∧ n ≫ χ = φ := by
  let χ := ProductQuotientWittFactor.left ≫ q ≫ g
  refine ⟨χ,inferInstance,?_⟩
  have he : n ≫ χ = (n ≫ ProductQuotientWittFactor.left ≫ q) ≫ g := by simp only [χ,Category.assoc]
  rw [he,hcomm,Category.assoc,hr,Category.comp_id]

/-- The quotient description for a finite subgroup, together with the character
extension triangle. -/
def CharacterExtension {M : Over (NaiveOrthogonal.Base (A := k))}
    (nM : M ⟶ G) (φ : M ⟶ AdditiveGroupScheme.object k) : Prop :=
  ∃ χ : G ⟶ AdditiveGroupScheme.object k, IsMonHom χ ∧ nM ≫ χ = φ

end LocalDensityMass.NonreducedProductQuotientWitt
