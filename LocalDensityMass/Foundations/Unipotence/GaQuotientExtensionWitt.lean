import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionComparison
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleWittPullback

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.GaQuotientExtensionWitt
open AffineEtaleReduction AffineGaExtensionDescent PolynomialCocycleHalving GaQuotientExtensionComparison
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
abbrev R := AdditiveGroupScheme.Ring k
abbrev inclusion : affine (A := k) (R (k := k)) ⟶ AdditiveGroupScheme.object k := 𝟙 _
variable (S : Type u) [CommRing S] [Algebra k S] [Algebra ((R (k := k))) S] [IsScalarTower k ((R (k := k))) S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) ((R (k := k))) S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) ((R (k := k))) S) η[affine (A := k) ((R (k := k)))])
  [Module.FaithfullyFlat ((R (k := k))) S]
/-- Ga-quotient extension Witt pullback,including the Ga kernel diagram. -/
theorem exists_witt_pullback [CharP k 2] [PerfectRing k 2] :
    ∃ A B : LineRing (R := k),
      P S i hk = coboundary B + productCocycle A ∧
      IsMonHom (PolynomialCocycleExtension.gaMap k A) ∧
      IsMonHom (comparison S i hk ≫ PolynomialCocycleExtension.wittMap k A B) ∧
      i ≫ comparison S i hk ≫ PolynomialCocycleExtension.wittMap k A B = WittTwo.inclusion k ∧
      IsPullback (projectionH S)
        (comparison S i hk ≫ PolynomialCocycleExtension.wittMap k A B)
        (PolynomialCocycleExtension.gaMap k A) (WittTwo.projection k) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
  obtain ⟨A,B,ha,hA0,hB0,hf⟩ := exists_witt_pullback_coordinates
    (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
  letI := PolynomialCocycleExtension.gaMap_isMonHom k A ha hA0
  letI := PolynomialCocycleExtension.wittMap_isMonHom k (P S i hk)
    (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk) A B ha hA0 hB0 hf
  letI := comparison_isMonHom S i hk
  refine ⟨A,B,hf,inferInstance,CategoryTheory.instIsMonHomComp _ _,?_,?_⟩
  · exact GaExtensionPolynomialComparison.witt_kernel _ i hk (sectionMap S i hk) (sectionProjection S i hk)
      ((inclusion (k := k))) (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
      (AffineGaExtensionSection.section_unit ((R (k := k))) S i hk) A B hA0 hB0
  · simpa only [Category.id_comp] using (isPullback S i hk).paste_vert (PolynomialCocycleExtension.isPullback k
      (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk) A B)
end LocalDensityMass.GaQuotientExtensionWitt
