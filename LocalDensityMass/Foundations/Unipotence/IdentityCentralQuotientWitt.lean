import LocalDensityMass.Foundations.Unipotence.ProductQuotientWittFactor
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.Representations.IdentityCentralPrimitiveCharacters

/-! The Witt extension obstruction for all E maps.
No Witt extension/pushout/classification or primitive-generation certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance quotientGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance quotientAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance quotientReduced : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance quotientGammaReduced : _root_.IsReduced
    (NaiveOrthogonal.globalRing (L.identityCentralElementaryObject D m hm)) := inferInstance
local instance quotientTarget : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ
local instance quotientGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ


abbrev identityCentralGaProduct :=
  L.identityCentralElementaryObject D m hm ⊗ AdditiveGroupScheme.object κ

/-- E facts feed the product obstruction. No source-model input. -/
theorem identityCentralGaProductWitt_first_zero
    (f : L.identityCentralGaProduct D m hm ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ (L.identityCentralGaProduct D m hm) f).first = 0 :=
  ProductQuotientWittFactor.product_first_zero
    (L.identityCentralElementary_whole_square D m hm) f

variable {Y : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj Y]
  (q : L.identityCentralGaProduct D m hm ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

include hff in
/-- No Reduced/Smooth/exponent/finite-type or model premise is placed on Y. -/
theorem identityCentralGaQuotientWitt_factor
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] :
    ∃! g : Y ⟶ AdditiveGroupScheme.object κ,
      IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f :=
  ProductQuotientWittFactor.exists_unique_factor
    (L.identityCentralElementary_whole_square D m hm) q hff f

include hff in
/-- The Witt kernel triangle supplies Ga retraction after quotient descent. -/
theorem identityCentralGaQuotientWitt_retract
    (i : AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom i]
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] (hi : i ≫ f = WittTwo.inclusion κ) :
    ∃ g : Y ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ i ≫ g = 𝟙 _ :=
  ProductQuotientWittFactor.exists_retract
    (L.identityCentralElementary_whole_square D m hm) q hff i f hi

end LocalDensityMass.BasedLattice
