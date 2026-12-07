import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveSubgroupCoordinates
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteQuotientCocycleReflection

/-! Every whole normalized symmetric Gamma(H) tensor cocycle has its
unique bounded polynomial cocycle. H may be nonreduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteAdditiveSubgroupCocycle
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (H : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj H] [IsFinite H.hom]
local instance ownAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance ownFinite : Module.Finite k (NaiveOrthogonal.globalRing H) := ComponentAffine.finiteScheme_globalFinite H
local instance ownGammaGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H
local instance ownGammaIsoGroup : IsMonHom (ComponentAffine.globalIso H).hom := CategoryTheory.isMonHom_ofIso _
local instance ownGammaIsoInvGroup : IsMonHom (ComponentAffine.globalIso H).inv := CategoryTheory.instIsMonHomInvOfHom _
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
local instance ownCoordinateClosed : IsClosedImmersion (FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j).left := by
  change IsClosedImmersion ((ComponentAffine.globalIso H).inv.left ≫ j.left)
  infer_instance
local instance ownCoordinateMonHom : IsMonHom (FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j) :=
  CategoryTheory.instIsMonHomComp _ _

abbrev R := NaiveOrthogonal.globalRing H
abbrev P := FiniteAdditiveSubgroupCoordinates.polynomial H j
abbrev Q := AdjoinRoot (P H j)

def nativeDelta : R H →ₐ[k] R H ⊗[k] R H := comultiplication (A := k) (R H)
def nativeEpsilon : R H →ₐ[k] k := counit (A := k) (R H)

def toQuotient (z : R H ⊗[k] R H) : Q H j ⊗[k] Q H j :=
  TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).symm.toAlgHom z

def evaluate : PolynomialCocycleHalving.PairRing (R := k) →ₐ[k] R H ⊗[k] R H :=
  (TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom).comp
    (FinitePolynomialTensorLift.evaluate (P H j))

/-- The entire evaluation uses both universal subgroup coordinates. -/
theorem coordinate_evaluate : evaluate H j = aeval (fun i : Fin 2 => if i = 0 then
    AffineFiniteAdditiveSubgroup.generator (R H) (FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j) ⊗ₜ[k] (1 : R H)
  else (1 : R H) ⊗ₜ[k]
    AffineFiniteAdditiveSubgroup.generator (R H) (FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [evaluate,TensorAdditiveCocycle.squareMap,FinitePolynomialTensorLift.evaluate,
    FiniteAdditiveSubgroupCoordinates.root_coordinate]

def lift (z : R H ⊗[k] R H) : PolynomialCocycleHalving.PairRing (R := k) :=
  FinitePolynomialTensorLift.lift (P H j) (FiniteAdditiveSubgroupCoordinates.monic H j) (toQuotient H j z)

theorem lift_bounded (z : R H ⊗[k] R H) :
    lift H j z ∈ FinitePolynomialTensorLift.bounded (P H j).natDegree :=
  FinitePolynomialTensorLift.lift_bounded _ _ _

theorem evaluate_lift (z : R H ⊗[k] R H) : evaluate H j (lift H j z) = z := by
  unfold evaluate lift
  rw [AlgHom.comp_apply,FinitePolynomialTensorLift.evaluate_lift]
  change ((TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom).comp
    (TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).symm.toAlgHom)) z = z
  exact AlgHom.congr_fun (TensorAdditiveCocycle.squareMap_inverse
    (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).symm) z

theorem delta_comparison :
    (TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom).comp
      (FiniteAdditiveSubgroupCoordinates.delta H j) =
      (nativeDelta H).comp (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom :=
  AffineFiniteAdditiveSubgroup.initial_delta (R H) (FiniteAdditiveSubgroupCoordinates.coordinateInclusion H j)

theorem epsilon_comparison : FiniteAdditiveSubgroupCoordinates.epsilon H j =
    (nativeEpsilon H).comp (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom := rfl

/-- Tensor equations on same Gamma, not a supplied polynomial certificate. -/
theorem normalized_lift (z : R H ⊗[k] R H) :
    TensorAdditiveCocycle.Normalized (nativeDelta H) (nativeEpsilon H) z ↔
      FiniteQuotientCocycleReflection.PolynomialNormalized (lift H j z) := by
  have hn := TensorAdditiveCocycle.normalized_equiv (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j)
    (FiniteAdditiveSubgroupCoordinates.delta H j) (nativeDelta H)
    (FiniteAdditiveSubgroupCoordinates.epsilon H j) (nativeEpsilon H)
    (delta_comparison H j) (epsilon_comparison H j) (toQuotient H j z)
  have hv : TensorAdditiveCocycle.squareMap (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).toAlgHom
      (toQuotient H j z) = z := by
    exact AlgHom.congr_fun (TensorAdditiveCocycle.squareMap_inverse
      (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).symm) z
  rw [hv] at hn
  exact hn.symm.trans (FiniteQuotientCocycleReflection.normalized_lift (P H j)
    (FiniteAdditiveSubgroupCoordinates.delta H j) (FiniteAdditiveSubgroupCoordinates.epsilon H j)
    (FiniteAdditiveSubgroupCoordinates.delta_root H j) (FiniteAdditiveSubgroupCoordinates.epsilon_root H j)
    (FiniteAdditiveSubgroupCoordinates.monic H j) (toQuotient H j z))

/-- Unique polynomial cocycle,including both normalizations and whole symmetry. -/
theorem exists_unique (z : R H ⊗[k] R H)
    (hz : TensorAdditiveCocycle.Normalized (nativeDelta H) (nativeEpsilon H) z) :
    ∃! p : PolynomialCocycleHalving.PairRing (R := k),
      p ∈ FinitePolynomialTensorLift.bounded (P H j).natDegree ∧ evaluate H j p = z ∧
        FiniteQuotientCocycleReflection.PolynomialNormalized p := by
  refine ⟨lift H j z,⟨lift_bounded H j z,evaluate_lift H j z,(normalized_lift H j z).mp hz⟩,?_⟩
  intro p hp
  apply FinitePolynomialTensorLift.lift_unique (P H j) (FiniteAdditiveSubgroupCoordinates.monic H j)
    (toQuotient H j z) p hp.1
  apply TensorAdditiveCocycle.squareMap_injective (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j)
  have he := AlgHom.congr_fun (TensorAdditiveCocycle.squareMap_inverse
    (FiniteAdditiveSubgroupCoordinates.quotientEquiv H j).symm) z
  exact hp.2.1.trans he.symm
end LocalDensityMass.FiniteAdditiveSubgroupCocycle
