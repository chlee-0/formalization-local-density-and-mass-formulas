import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterTermination
import LocalDensityMass.Foundations.Representations.CharacterSeriesTermination
import LocalDensityMass.Foundations.Representations.IdentityCentralCharacterInvariant

/-! Whole finite character intersections inside same E their
closed group geometry and feed the first-image extension producer. -/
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
local instance generationCharacterTerminationAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance generationCharacterTerminationAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance generationCharacterTerminationAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance characterTerminationGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance characterTerminationAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance characterTerminationFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance characterTerminationComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance characterTerminationGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- A finite chosen history terminates at the whole unit subgroup.
Every stage invariant is supplied by the base and chosen step;finite
termination is derived from finite-type coordinate Noetherianity.
The resulting characters separate every scheme-valued point. -/
theorem identityCentralCharacterIntersection_exists_terminal_separating :
    ∃ cs : List (WholeCharacterIntersection.Character (L.identityCentralElementaryObject D m hm)),
      CharacterSeriesTermination.Chosen cs ∧
      CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage cs) ∧
      (letI := (WholeCharacterIntersection.stage cs).group;
        (𝟙 (WholeCharacterIntersection.stage cs).object) = 1) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p q : X ⟶ L.identityCentralElementaryObject D m hm),
        (∀ χ ∈ cs, p ≫ χ.1 = q ≫ χ.1) ↔ p = q) := by
  exact AffineCenter.centralCharacterIntersection_exists_terminal_separating (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)
end LocalDensityMass.BasedLattice
