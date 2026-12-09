import LocalDensityMass.Foundations.Unipotence.AffineCocycleGlobalEvaluation
import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionCocycle
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleEvaluation
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Finite-H section cocycle evaluation on every scheme. The negative
polynomial matches the law y+w-f, without a receiving field premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory MvPolynomial
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteGaExtensionEvaluation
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
variable (j : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
abbrev R := NaiveOrthogonal.globalRing H
abbrev inclusion : affine (A := k) (R H) ⟶ AdditiveGroupScheme.object k := FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j
local instance ownInclusionMonHom : IsMonHom (inclusion H j) := CategoryTheory.instIsMonHomComp _ _

/-- Whole polynomial evaluation uses both additive coordinates. -/
theorem polynomial_value (P : PairRing (R := k)) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) (R H)) :
    pairValue P (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ inclusion H j)).toAdd
      (AdditiveGroupScheme.schemePointsMulEquiv k X (q ≫ inclusion H j)).toAdd =
      Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv (R H) X p)
        (NaiveOrthogonal.affineOverHomEquiv (R H) X q) (FiniteAdditiveSubgroupCocycle.evaluate H j P) := by
  let g := AffineFiniteAdditiveSubgroup.generator (R H) (inclusion H j)
  have hv (p : X ⟶ affine (A := k) (R H)) :
      (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ inclusion H j)).toAdd =
        (NaiveOrthogonal.affineOverHomEquiv (R H) X p) g := by
    rw [← AffinePrimitiveAdditiveMap.map_coordinate (R H) (inclusion H j)]
    exact AffinePrimitiveAdditiveMap.point_value (R H) g X p
  rw [hv,hv]
  have he : (Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv (R H) X p)
      (NaiveOrthogonal.affineOverHomEquiv (R H) X q)).comp (FiniteAdditiveSubgroupCocycle.evaluate H j) =
      aeval (fun n : Fin 2 => if n=0 then (NaiveOrthogonal.affineOverHomEquiv (R H) X p) g
        else (NaiveOrthogonal.affineOverHomEquiv (R H) X q) g) := by
    rw [FiniteAdditiveSubgroupCocycle.coordinate_evaluate]
    apply MvPolynomial.algHom_ext
    intro n
    fin_cases n <;> simp [g,Algebra.TensorProduct.productMap_apply_tmul]
  exact (AlgHom.congr_fun he P).symm

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (R H) S] [IsScalarTower k (R H) S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) (R H) S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) (R H) S) η[affine (A := k) (R H)])
  [Module.FaithfullyFlat (R H) S]

def polynomial : PairRing (R := k) := -FiniteGaExtensionCocycle.polynomial H j S i hk

theorem polynomial_normalized : FiniteQuotientCocycleReflection.PolynomialNormalized (polynomial H j S i hk) := by
  obtain ⟨hc,hs,hl,hr⟩ := FiniteGaExtensionCocycle.polynomial_normalized H j S i hk
  have hd : defect (polynomial H j S i hk) = -defect (FiniteGaExtensionCocycle.polynomial H j S i hk) := by
    simp only [polynomial,defect,map_neg]
    abel
  refine ⟨?_,?_,?_,?_⟩
  · rw [hd,hc,neg_zero]
  · simpa only [polynomial,swap,map_neg] using congrArg Neg.neg hs
  · simpa only [polynomial,leftZero,map_neg,neg_zero] using congrArg Neg.neg hl
  · simpa only [polynomial,rightZero,map_neg,neg_zero] using congrArg Neg.neg hr

/-- Entire section defect equals negative polynomial evaluation on all schemes. -/
theorem defect_value (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) (R H)) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X
      (GaExtensionSectionCocycle.defect (projection (k := k) (R H) S) i hk
        (AffineGaExtensionSection.schemeSection (R H) S i hk)
        (AffineGaExtensionSection.section_projection (R H) S i hk) p q)).toAdd =
      -pairValue (polynomial H j S i hk)
        (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ inclusion H j)).toAdd
        (AdditiveGroupScheme.schemePointsMulEquiv k X (q ≫ inclusion H j)).toAdd := by
  rw [polynomial,pairValue,map_neg,neg_neg]
  have he := polynomial_value H j (FiniteGaExtensionCocycle.polynomial H j S i hk) X p q
  rw [FiniteGaExtensionCocycle.polynomial_evaluate] at he
  exact (AffineCocycleGlobalEvaluation.tensor_global (R H) (projection (k := k) (R H) S) i hk
    (AffineGaExtensionSection.schemeSection (R H) S i hk)
    (AffineGaExtensionSection.section_projection (R H) S i hk) X p q).symm.trans he.symm
end LocalDensityMass.FiniteGaExtensionEvaluation
