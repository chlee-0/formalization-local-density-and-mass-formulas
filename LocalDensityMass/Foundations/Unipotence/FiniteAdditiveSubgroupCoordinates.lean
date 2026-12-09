import LocalDensityMass.Foundations.Unipotence.AffineFiniteAdditiveSubgroup
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness

/-! Same finite closed H TO Ga:finite Gamma,defining monic quotient,
whole coordinate maps and base-scheme/group comparison.No model input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteAdditiveSubgroupCoordinates
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (H : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj H] [IsFinite H.hom]
local instance ownAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance ownFinite : Module.Finite k (NaiveOrthogonal.globalRing H) :=
  ComponentAffine.finiteScheme_globalFinite H
local instance ownGammaGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H
local instance ownGammaIsoGroup : IsMonHom (ComponentAffine.globalIso H).hom :=
  CategoryTheory.isMonHom_ofIso _
local instance ownGammaIsoInvGroup : IsMonHom (ComponentAffine.globalIso H).inv :=
  CategoryTheory.instIsMonHomInvOfHom _
local instance finiteSubgroupGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (j : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]

def coordinateInclusion : affine (A := k) (NaiveOrthogonal.globalRing H) ⟶ AdditiveGroupScheme.object k :=
  (ComponentAffine.globalIso H).inv ≫ j
local instance coordinateInclusionClosed : IsClosedImmersion (coordinateInclusion H j).left := by
  change IsClosedImmersion ((ComponentAffine.globalIso H).inv.left ≫ j.left)
  infer_instance
local instance coordinateInclusionGroup : IsMonHom (coordinateInclusion H j) :=
  CategoryTheory.instIsMonHomComp _ _

def polynomial : Polynomial k :=
  AffineFiniteAdditiveSubgroup.polynomial (NaiveOrthogonal.globalRing H) (coordinateInclusion H j)

theorem monic : (polynomial H j).Monic := AffineFiniteAdditiveSubgroup.polynomial_monic _ _

def quotientEquiv : AdjoinRoot (polynomial H j) ≃ₐ[k] NaiveOrthogonal.globalRing H :=
  AffineFiniteAdditiveSubgroup.quotientEquiv _ (coordinateInclusion H j)

theorem root_coordinate : quotientEquiv H j (AdjoinRoot.root _) =
    AffineFiniteAdditiveSubgroup.generator _ (coordinateInclusion H j) :=
  AffineFiniteAdditiveSubgroup.quotientEquiv_root _ _

def schemeIso : affine (A := k) (AdjoinRoot (polynomial H j)) ≅ H :=
  (AffineFiniteAdditiveSubgroup.quotientAffineIso _ (coordinateInclusion H j)).trans
    (ComponentAffine.globalIso H).symm

def quotientGroup : GrpObj (affine (A := k) (AdjoinRoot (polynomial H j))) :=
  GrpObj.ofIso (schemeIso H j).symm

theorem schemeIso_group : letI := quotientGroup H j
    IsMonHom (schemeIso H j).hom ∧ IsMonHom (schemeIso H j).inv := by
  letI := quotientGroup H j
  letI : IsMonHom (schemeIso H j).symm.hom := CategoryTheory.isMonHom_ofIso (schemeIso H j).symm
  exact ⟨CategoryTheory.instIsMonHomInvOfHom (schemeIso H j).symm,
    CategoryTheory.isMonHom_ofIso (schemeIso H j).symm⟩

def delta : AdjoinRoot (polynomial H j) →ₐ[k] AdjoinRoot (polynomial H j) ⊗[k] AdjoinRoot (polynomial H j) :=
  AffineFiniteAdditiveSubgroup.delta _ (coordinateInclusion H j)

def epsilon : AdjoinRoot (polynomial H j) →ₐ[k] k :=
  AffineFiniteAdditiveSubgroup.epsilon _ (coordinateInclusion H j)

def sigma : AdjoinRoot (polynomial H j) →ₐ[k] AdjoinRoot (polynomial H j) :=
  AffineFiniteAdditiveSubgroup.sigma _ (coordinateInclusion H j)

theorem delta_root : delta H j (AdjoinRoot.root _) =
    1 ⊗ₜ[k] AdjoinRoot.root (polynomial H j) + AdjoinRoot.root (polynomial H j) ⊗ₜ[k] 1 :=
  AffineFiniteAdditiveSubgroup.delta_root _ _

theorem epsilon_root : epsilon H j (AdjoinRoot.root _) = 0 :=
  AffineFiniteAdditiveSubgroup.epsilon_root _ _

theorem sigma_root : sigma H j (AdjoinRoot.root _) = -AdjoinRoot.root (polynomial H j) :=
  AffineFiniteAdditiveSubgroup.sigma_root _ _
end LocalDensityMass.FiniteAdditiveSubgroupCoordinates
