import LocalDensityMass.Foundations.Unipotence.AffineCocycleGlobalEvaluation
import LocalDensityMass.Foundations.Unipotence.GaPolynomialTensorCocycle
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleEvaluation
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Ga-quotient section cocycle evaluation on every scheme. The negative
polynomial matches the law y+w-f, without a receiving field premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory MvPolynomial
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.GaQuotientExtensionEvaluation
open AffineEtaleReduction AffineGaExtensionDescent PolynomialCocycleHalving
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
abbrev R := AdditiveGroupScheme.Ring k
abbrev inclusion : affine (A := k) (R (k := k)) ⟶ AdditiveGroupScheme.object k := 𝟙 _

/-- Whole polynomial evaluation uses both additive coordinates. -/
theorem polynomial_value (P : PairRing (R := k)) (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) ((R (k := k)))) :
    pairValue P (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ (inclusion (k := k)))).toAdd
      (AdditiveGroupScheme.schemePointsMulEquiv k X (q ≫ (inclusion (k := k)))).toAdd =
      Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X p)
        (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X q) (GaPolynomialTensorCocycle.evaluate P) := by
  let g := AdditiveGroupScheme.coordinate k
  have hv (p : X ⟶ affine (A := k) ((R (k := k)))) :
      (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ (inclusion (k := k)))).toAdd =
        (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X p) g := by
    change (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) X
      (p ≫ (𝟙 _))) (AdditiveGroupScheme.coordinate k) = _
    simp only [Category.comp_id]
    rfl
  rw [hv,hv]
  have he : (Algebra.TensorProduct.productMap (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X p)
      (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X q)).comp (GaPolynomialTensorCocycle.evaluate) =
      aeval (fun n : Fin 2 => if n=0 then (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X p) g
        else (NaiveOrthogonal.affineOverHomEquiv ((R (k := k))) X q) g) := by
    unfold GaPolynomialTensorCocycle.evaluate
    apply MvPolynomial.algHom_ext
    intro n
    fin_cases n <;> simp [g,GaPolynomialTensorCocycle.r,Algebra.TensorProduct.productMap_apply_tmul]
  exact (AlgHom.congr_fun he P).symm

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra ((R (k := k))) S] [IsScalarTower k ((R (k := k))) S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) ((R (k := k))) S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) ((R (k := k))) S) η[affine (A := k) ((R (k := k)))])
  [Module.FaithfullyFlat ((R (k := k))) S]

def tensorCocycle : (R (k := k)) ⊗[k] (R (k := k)) :=
  AffineGaExtensionOwnCocycle.tensorCocycle (R (k := k)) S i hk

theorem tensor_normalized : TensorAdditiveCocycle.Normalized
    (comultiplication (A := k) (R (k := k))) (counit (A := k) (R (k := k))) (tensorCocycle S i hk) :=
  AffineGaExtensionOwnCocycle.normalized (R (k := k)) S i hk

def positivePolynomial : PairRing (R := k) := GaPolynomialTensorCocycle.inverse (tensorCocycle S i hk)

theorem positivePolynomial_evaluate : GaPolynomialTensorCocycle.evaluate (positivePolynomial S i hk) = tensorCocycle S i hk :=
  GaPolynomialTensorCocycle.evaluate_inverse _

theorem positivePolynomial_normalized : FiniteQuotientCocycleReflection.PolynomialNormalized (positivePolynomial S i hk) :=
  (GaPolynomialTensorCocycle.normalized_inverse _).mp (tensor_normalized S i hk)

def polynomial : PairRing (R := k) := -positivePolynomial S i hk

theorem polynomial_normalized : FiniteQuotientCocycleReflection.PolynomialNormalized (polynomial S i hk) := by
  obtain ⟨hc,hs,hl,hr⟩ := positivePolynomial_normalized S i hk
  have hd : defect (polynomial S i hk) = -defect (positivePolynomial S i hk) := by
    simp only [polynomial,defect,map_neg]
    abel
  refine ⟨?_,?_,?_,?_⟩
  · rw [hd,hc,neg_zero]
  · simpa only [polynomial,swap,map_neg] using congrArg Neg.neg hs
  · simpa only [polynomial,leftZero,map_neg,neg_zero] using congrArg Neg.neg hl
  · simpa only [polynomial,rightZero,map_neg,neg_zero] using congrArg Neg.neg hr

/-- Entire section defect equals negative polynomial evaluation on all schemes. -/
theorem defect_value (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) ((R (k := k)))) :
    (AdditiveGroupScheme.schemePointsMulEquiv k X
      (GaExtensionSectionCocycle.defect (projection (k := k) ((R (k := k))) S) i hk
        (AffineGaExtensionSection.schemeSection ((R (k := k))) S i hk)
        (AffineGaExtensionSection.section_projection ((R (k := k))) S i hk) p q)).toAdd =
      -pairValue (polynomial S i hk)
        (AdditiveGroupScheme.schemePointsMulEquiv k X (p ≫ (inclusion (k := k)))).toAdd
        (AdditiveGroupScheme.schemePointsMulEquiv k X (q ≫ (inclusion (k := k)))).toAdd := by
  rw [polynomial,pairValue,map_neg,neg_neg]
  have he := polynomial_value (positivePolynomial S i hk) X p q
  rw [positivePolynomial_evaluate] at he
  exact (AffineCocycleGlobalEvaluation.tensor_global ((R (k := k))) (projection (k := k) ((R (k := k))) S) i hk
    (AffineGaExtensionSection.schemeSection ((R (k := k))) S i hk)
    (AffineGaExtensionSection.section_projection ((R (k := k))) S i hk) X p q).symm.trans he.symm
end LocalDensityMass.GaQuotientExtensionEvaluation
