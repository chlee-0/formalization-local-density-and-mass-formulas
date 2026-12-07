import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingEvaluation
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation
import LocalDensityMass.Foundations.Representations.IdentityCentralCharacterClosed
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralPrimitiveSkewModule

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance envelopingEnvelopingEvaluationAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance envelopingEnvelopingEvaluationAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance envelopingEnvelopingEvaluationAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance envelopingGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance envelopingAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance envelopingFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance envelopingComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance envelopingGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance envelopingReduced : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2

local instance envelopingHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance envelopingGammaAlgebra : Algebra κ (L.identityCentralElementaryGamma D m hm) :=
  (L.identityCentralElementaryHopf D m hm).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance envelopingCoordinate : GrpObj (affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _

local instance schemeEnvelopingCoordinate : GrpObj
    (@affine κ inferInstance (L.identityCentralElementaryGamma D m hm) inferInstance
      (NaiveOrthogonal.globalAlgebra (L.identityCentralElementaryObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _

/-- The canonical evaluation on same primitive module. -/
def identityCentralEnvelopingEvaluation :
    PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (L.identityCentralElementaryGamma D m hm) →ₐ[κ]
      L.identityCentralElementaryGamma D m hm :=
  PrimitiveEnvelopingEvaluation.evaluation κ _

/-- Canonical v_E into U(P(E)); no duality, FG or embedding certificate is an input. -/
def identityCentralEnvelopingMap : L.identityCentralElementaryObject D m hm ⟶
    affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (L.identityCentralElementaryGamma D m hm)) :=
  (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
    PrimitiveEnvelopingEvaluation.affineMap κ _

theorem identityCentralEnvelopingEvaluation_generator
    (r : L.identityCentralPrimitives D m hm) :
    L.identityCentralEnvelopingEvaluation D m hm
      (FrobeniusEnvelopingAlgebra.generator κ _ (L.identityCentralPrimitiveFrobenius D m hm) r) = r := by
  exact AffineCenter.centralEnvelopingEvaluation_generator (L.reducedKernelIdentityObject D m hm) r

/-- Finite characters supply entire canonical evaluation surjectivity. -/
theorem identityCentralEnvelopingEvaluation_surjective :
    Function.Surjective (L.identityCentralEnvelopingEvaluation D m hm) := by
  exact AffineCenter.centralEnvelopingEvaluation_surjective (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

/-- Both group diagrams and CLOSED immersion for same v_E.
PBW/evaluation injectivity,skew finite generation and classification remain separate. -/
theorem identityCentralEnvelopingMap_group_closed :
    letI envelopingTarget : GrpObj (affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (L.identityCentralElementaryGamma D m hm))) :=
      FrobeniusEnvelopingGroup.group κ (L.identityCentralPrimitives D m hm)
        (L.identityCentralPrimitiveFrobenius D m hm);
    IsMonHom (L.identityCentralEnvelopingMap D m hm) ∧
      IsClosedImmersion (L.identityCentralEnvelopingMap D m hm).left := by
  exact AffineCenter.centralEnvelopingMap_group_closed (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)
end LocalDensityMass.BasedLattice
