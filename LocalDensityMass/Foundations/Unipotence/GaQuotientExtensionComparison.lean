import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionEvaluation
import LocalDensityMass.Foundations.Unipotence.GaExtensionPolynomialComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The Ga-quotient extension itself is a polynomial and Witt
pullback. Its section,polynomial and evaluation identity are all constructed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.GaQuotientExtensionComparison
open AffineEtaleReduction AffineGaExtensionDescent PolynomialCocycleHalving
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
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
abbrev P := GaQuotientExtensionEvaluation.polynomial S i hk
abbrev hc := (GaQuotientExtensionEvaluation.polynomial_normalized S i hk).1
abbrev hp := (GaQuotientExtensionEvaluation.polynomial_normalized S i hk).2.1
abbrev hl := (GaQuotientExtensionEvaluation.polynomial_normalized S i hk).2.2.1
abbrev hr := (GaQuotientExtensionEvaluation.polynomial_normalized S i hk).2.2.2
abbrev sectionMap := AffineGaExtensionSection.schemeSection ((R (k := k))) S i hk
abbrev sectionProjection := AffineGaExtensionSection.section_projection ((R (k := k))) S i hk

def comparison : affine (A := k) S ⟶ PolynomialCocycleExtension.object k :=
  GaExtensionPolynomialComparison.comparison (projection (k := k) ((R (k := k))) S) i hk (sectionMap S i hk)
    (sectionProjection S i hk) ((inclusion (k := k))) (P S i hk)
    (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)

theorem comparison_isMonHom :
    letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
    IsMonHom (comparison S i hk) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
  exact GaExtensionPolynomialComparison.comparison_isMonHom _ i hk (sectionMap S i hk) (sectionProjection S i hk)
    ((inclusion (k := k))) (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
    (AffineGaExtensionSection.section_unit ((R (k := k))) S i hk) (GaQuotientExtensionEvaluation.defect_value S i hk)

theorem coordinate_isPullback : IsPullback (projection (k := k) ((R (k := k))) S) (comparison S i hk)
    ((inclusion (k := k))) (PolynomialCocycleExtension.projection k) :=
  GaExtensionPolynomialComparison.isPullback _ i hk (sectionMap S i hk) (sectionProjection S i hk)
    ((inclusion (k := k))) (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)

/-- Same Ga quotient. The bottom map is the identity. -/
def projectionH : affine (A := k) S ⟶ AdditiveGroupScheme.object k := projection (k := k) (R (k := k)) S

theorem projectionH_isMonHom : IsMonHom (projectionH (k := k) S) := by
  change IsMonHom (projection (k := k) (R (k := k)) S)
  infer_instance

theorem isPullback : IsPullback (projectionH (k := k) S) (comparison S i hk)
    (𝟙 (AdditiveGroupScheme.object k)) (PolynomialCocycleExtension.projection k) :=
  coordinate_isPullback S i hk

/-- The comparison itself is a scheme isomorphism because its base map is identity. -/
theorem comparison_isIso : IsIso (comparison S i hk) := (isPullback S i hk).isIso_snd_of_isIso

def polynomialIso : affine (A := k) S ≅ PolynomialCocycleExtension.object k := by
  letI := comparison_isIso S i hk
  exact asIso (comparison S i hk)

theorem polynomialIso_hom : (polynomialIso S i hk).hom = comparison S i hk := rfl

theorem polynomialIso_projection : (polynomialIso S i hk).hom ≫ PolynomialCocycleExtension.projection k = projectionH S := by
  exact (isPullback S i hk).w.symm.trans (Category.comp_id _)

theorem polynomialIso_inverse_projection : (polynomialIso S i hk).inv ≫ projectionH S = PolynomialCocycleExtension.projection k := by
  rw [← polynomialIso_projection S i hk,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem polynomialIso_inverse_isMonHom :
    letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
    IsMonHom (polynomialIso S i hk).inv := by
  letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P S i hk) (hc S i hk) (hp S i hk) (hl S i hk) (hr S i hk)
  letI : IsMonHom (polynomialIso S i hk).hom := by
    change IsMonHom (comparison S i hk)
    exact comparison_isMonHom S i hk
  exact CategoryTheory.instIsMonHomInvOfHom (polynomialIso S i hk)

/-- Both inverse scheme maps to the categorical cocycle pullback. -/
def comparisonIso : affine (A := k) S ≅ pullback (𝟙 (AdditiveGroupScheme.object k)) (PolynomialCocycleExtension.projection k) :=
  (isPullback S i hk).isoPullback

theorem comparisonIso_projection : (comparisonIso S i hk).hom ≫ pullback.fst _ _ = projectionH S :=
  (isPullback S i hk).isoPullback_hom_fst

theorem comparisonIso_polynomial : (comparisonIso S i hk).hom ≫ pullback.snd _ _ = comparison S i hk :=
  (isPullback S i hk).isoPullback_hom_snd

theorem comparisonIso_inverse_projection : (comparisonIso S i hk).inv ≫ projectionH S = pullback.fst _ _ :=
  (isPullback S i hk).isoPullback_inv_fst

theorem comparisonIso_inverse_polynomial : (comparisonIso S i hk).inv ≫ comparison S i hk = pullback.snd _ _ :=
  (isPullback S i hk).isoPullback_inv_snd

end LocalDensityMass.GaQuotientExtensionComparison
