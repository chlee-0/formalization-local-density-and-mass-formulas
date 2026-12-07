import LocalDensityMass.Foundations.Unipotence.AffineGaExtensionCocycle
import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveSubgroupCocycle

/-! A finite-H commutative Ga extension supplies its tensor
and bounded polynomial Hochschild cocycle. No tensor equation is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteGaExtensionCocycle
open AffineEtaleReduction AffineGaExtensionDescent
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H] [IsFinite H.hom]
local instance ownAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance ownFinite : Module.Finite k (NaiveOrthogonal.globalRing H) := ComponentAffine.finiteScheme_globalFinite H
local instance ownGammaGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing H)) := AffineFieldFlat.coordinateGroup H
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
abbrev R := NaiveOrthogonal.globalRing H
variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (R H) S] [IsScalarTower k (R H) S]
  [GrpObj (affine (A := k) S)] [IsCommMonObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) (R H) S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) (R H) S) η[affine (A := k) (R H)])
  [Module.FaithfullyFlat (R H) S]

/-- Chosen from the constructed section defect, not a cocycle input. -/
def tensorCocycle : R H ⊗[k] R H := AffineGaExtensionOwnCocycle.tensorCocycle (R H) S i hk

theorem tensor_normalized : TensorAdditiveCocycle.Normalized
    (FiniteAdditiveSubgroupCocycle.nativeDelta H) (FiniteAdditiveSubgroupCocycle.nativeEpsilon H)
    (tensorCocycle H S i hk) := AffineGaExtensionOwnCocycle.normalized (R H) S i hk

def polynomial : PolynomialCocycleHalving.PairRing (R := k) :=
  FiniteAdditiveSubgroupCocycle.lift H j (tensorCocycle H S i hk)

theorem polynomial_bounded : polynomial H j S i hk ∈
    FinitePolynomialTensorLift.bounded (FiniteAdditiveSubgroupCocycle.P H j).natDegree :=
  FiniteAdditiveSubgroupCocycle.lift_bounded H j _

theorem polynomial_evaluate : FiniteAdditiveSubgroupCocycle.evaluate H j (polynomial H j S i hk) =
    tensorCocycle H S i hk := FiniteAdditiveSubgroupCocycle.evaluate_lift H j _

theorem polynomial_normalized : FiniteQuotientCocycleReflection.PolynomialNormalized (polynomial H j S i hk) :=
  (FiniteAdditiveSubgroupCocycle.normalized_lift H j _).mp (tensor_normalized H S i hk)

/-- Unique bounded polynomial with entire evaluation and all cocycle/unit/symmetry equations. -/
theorem exists_unique : ∃! p : PolynomialCocycleHalving.PairRing (R := k),
    p ∈ FinitePolynomialTensorLift.bounded (FiniteAdditiveSubgroupCocycle.P H j).natDegree ∧
      FiniteAdditiveSubgroupCocycle.evaluate H j p = tensorCocycle H S i hk ∧
      FiniteQuotientCocycleReflection.PolynomialNormalized p :=
  FiniteAdditiveSubgroupCocycle.exists_unique H j _ (tensor_normalized H S i hk)
end LocalDensityMass.FiniteGaExtensionCocycle
