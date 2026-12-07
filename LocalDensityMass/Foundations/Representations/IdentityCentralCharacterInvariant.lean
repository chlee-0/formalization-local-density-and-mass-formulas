import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterInvariant
import LocalDensityMass.Foundations.Representations.CharacterExtensionInvariant
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralFirstImageExtension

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
local instance generationCharacterInvariantAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance generationCharacterInvariantAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance generationCharacterInvariantAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance characterInvariantGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance characterInvariantAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance characterInvariantFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance characterInvariantComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance characterInvariantGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- CHOSEN-stage induction step: the preceding global extension
property constructs a proper whole cut with that same property.
This is an explicit induction hypothesis, not a generation/termination claim.
All first-image/kernel/FF/Witt inputs are produced from the stage. -/
theorem identityCentralCharacterIntersection_exists_extending_cut
    (cs : List (WholeCharacterIntersection.Character (L.identityCentralElementaryObject D m hm)))
    (hExt : CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage cs))
    (hN : letI := (WholeCharacterIntersection.stage cs).group
      (𝟙 (WholeCharacterIntersection.stage cs).object) ≠ 1) :
    ∃ χ : WholeCharacterIntersection.Character (L.identityCentralElementaryObject D m hm),
      (WholeCharacterIntersection.stage cs).inclusion ≫ χ.1 ≠ 1 ∧
        ¬ IsIso (WholeCharacterIntersection.projection (WholeCharacterIntersection.stage cs) χ) ∧
        CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage (χ :: cs)) := by
  exact AffineCenter.centralCharacterIntersection_exists_extending_cut (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm) cs hExt hN
end LocalDensityMass.BasedLattice
