import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionEvaluation
import LocalDensityMass.Foundations.Unipotence.GaExtensionPolynomialComparison
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleWittPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The finite-H extension itself is a polynomial and Witt
pullback. Its section,polynomial and evaluation identity are all constructed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteGaExtensionComparison
open AffineEtaleReduction AffineGaExtensionDescent PolynomialCocycleHalving
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H] [IsFinite H.hom]
local instance ownAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance ownFinite : Module.Finite k (NaiveOrthogonal.globalRing H) := ComponentAffine.finiteScheme_globalFinite H
local instance ownGammaGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing H)) := AffineFieldFlat.coordinateGroup H
local instance ownGammaIsoGroup : IsMonHom (ComponentAffine.globalIso H).hom := CategoryTheory.isMonHom_ofIso _
local instance ownGammaIsoInvGroup : IsMonHom (ComponentAffine.globalIso H).inv := CategoryTheory.instIsMonHomInvOfHom _
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
variable (j : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
abbrev R := NaiveOrthogonal.globalRing H
abbrev inclusion : affine (A := k) (R H) ⟶ AdditiveGroupScheme.object k := FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j
local instance ownInclusion : IsMonHom (inclusion H j) := CategoryTheory.instIsMonHomComp _ _
variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (R H) S] [IsScalarTower k (R H) S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) (R H) S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) (R H) S) η[affine (A := k) (R H)])
  [Module.FaithfullyFlat (R H) S]
abbrev P := FiniteGaExtensionEvaluation.polynomial H j S i hk
abbrev hc := (FiniteGaExtensionEvaluation.polynomial_normalized H j S i hk).1
abbrev hp := (FiniteGaExtensionEvaluation.polynomial_normalized H j S i hk).2.1
abbrev hl := (FiniteGaExtensionEvaluation.polynomial_normalized H j S i hk).2.2.1
abbrev hr := (FiniteGaExtensionEvaluation.polynomial_normalized H j S i hk).2.2.2
abbrev sectionMap := AffineGaExtensionSection.schemeSection (R H) S i hk
abbrev sectionProjection := AffineGaExtensionSection.section_projection (R H) S i hk

def comparison : affine (A := k) S ⟶ PolynomialCocycleExtension.object k :=
  GaExtensionPolynomialComparison.comparison (projection (k := k) (R H) S) i hk (sectionMap H S i hk)
    (sectionProjection H S i hk) (inclusion H j) (P H j S i hk)
    (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)

theorem comparison_isMonHom :
    letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
    IsMonHom (comparison H j S i hk) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
  exact GaExtensionPolynomialComparison.comparison_isMonHom _ i hk (sectionMap H S i hk) (sectionProjection H S i hk)
    (inclusion H j) (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
    (AffineGaExtensionSection.section_unit (R H) S i hk) (FiniteGaExtensionEvaluation.defect_value H j S i hk)

theorem coordinate_isPullback : IsPullback (projection (k := k) (R H) S) (comparison H j S i hk)
    (inclusion H j) (PolynomialCocycleExtension.projection k) :=
  GaExtensionPolynomialComparison.isPullback _ i hk (sectionMap H S i hk) (sectionProjection H S i hk)
    (inclusion H j) (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)

/-- Extension projection to same H through both Gamma inverses. -/
def projectionH : affine (A := k) S ⟶ H := projection (k := k) (R H) S ≫ (ComponentAffine.globalIso H).inv

theorem projectionH_isMonHom : IsMonHom (projectionH H S) := CategoryTheory.instIsMonHomComp _ _

/-- The H square is a pullback, not a quotient-model certificate. -/
theorem isPullback : IsPullback (projectionH H S) (comparison H j S i hk) j (PolynomialCocycleExtension.projection k) := by
  apply (coordinate_isPullback H j S i hk).of_iso (Iso.refl _) (ComponentAffine.globalIso H).symm
    (Iso.refl _) (Iso.refl _)
  · simp [projectionH]
  · simp
  · rfl
  · simp

/-- Both inverse scheme maps to the categorical cocycle pullback. -/
def comparisonIso : affine (A := k) S ≅ pullback j (PolynomialCocycleExtension.projection k) :=
  (isPullback H j S i hk).isoPullback

theorem comparisonIso_projection : (comparisonIso H j S i hk).hom ≫ pullback.fst _ _ = projectionH H S :=
  (isPullback H j S i hk).isoPullback_hom_fst

theorem comparisonIso_polynomial : (comparisonIso H j S i hk).hom ≫ pullback.snd _ _ = comparison H j S i hk :=
  (isPullback H j S i hk).isoPullback_hom_snd

theorem comparisonIso_inverse_projection : (comparisonIso H j S i hk).inv ≫ projectionH H S = pullback.fst _ _ :=
  (isPullback H j S i hk).isoPullback_inv_fst

theorem comparisonIso_inverse_polynomial : (comparisonIso H j S i hk).inv ≫ comparison H j S i hk = pullback.snd _ _ :=
  (isPullback H j S i hk).isoPullback_inv_snd

/-- Finite-H extension Witt pullback,including the Ga kernel diagram. -/
theorem exists_witt_pullback [CharP k 2] [PerfectRing k 2] :
    ∃ A B : LineRing (R := k),
      P H j S i hk = coboundary B + productCocycle A ∧
      IsMonHom (j ≫ PolynomialCocycleExtension.gaMap k A) ∧
      IsMonHom (comparison H j S i hk ≫ PolynomialCocycleExtension.wittMap k A B) ∧
      i ≫ comparison H j S i hk ≫ PolynomialCocycleExtension.wittMap k A B = WittTwo.inclusion k ∧
      IsPullback (projectionH H S)
        (comparison H j S i hk ≫ PolynomialCocycleExtension.wittMap k A B)
        (j ≫ PolynomialCocycleExtension.gaMap k A) (WittTwo.projection k) := by
  letI : GrpObj (PolynomialCocycleExtension.object k) :=
      PolynomialCocycleExtension.groupObject k (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
  obtain ⟨A,B,ha,hA0,hB0,hf⟩ := exists_witt_pullback_coordinates
    (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
  letI := PolynomialCocycleExtension.gaMap_isMonHom k A ha hA0
  letI := PolynomialCocycleExtension.wittMap_isMonHom k (P H j S i hk)
    (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk) A B ha hA0 hB0 hf
  letI := comparison_isMonHom H j S i hk
  refine ⟨A,B,hf,CategoryTheory.instIsMonHomComp _ _,CategoryTheory.instIsMonHomComp _ _,?_,?_⟩
  · exact GaExtensionPolynomialComparison.witt_kernel _ i hk (sectionMap H S i hk) (sectionProjection H S i hk)
      (inclusion H j) (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk)
      (AffineGaExtensionSection.section_unit (R H) S i hk) A B hA0 hB0
  · exact (isPullback H j S i hk).paste_vert (PolynomialCocycleExtension.isPullback k
      (P H j S i hk) (hc H j S i hk) (hp H j S i hk) (hl H j S i hk) (hr H j S i hk) A B)
end LocalDensityMass.FiniteGaExtensionComparison
