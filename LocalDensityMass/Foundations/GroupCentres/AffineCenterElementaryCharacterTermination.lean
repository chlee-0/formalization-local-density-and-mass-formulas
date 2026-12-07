import LocalDensityMass.Foundations.Representations.CharacterSeriesTermination
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterInvariant

/-! Whole finite character intersections inside same constructed E their
closed group geometry and feed the first-image extension producer. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance characterTerminationGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance characterTerminationAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance characterTerminationFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance characterTerminationComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance characterTerminationGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- A finite chosen history terminates at the whole unit subgroup.
Every stage invariant is supplied by the base and chosen step;finite
termination is derived from finite-type coordinate Noetherianity.
The resulting characters separate every scheme-valued point. -/
theorem centralCharacterIntersection_exists_terminal_separating :
    ∃ cs : List (WholeCharacterIntersection.Character (centralElementaryObject G)),
      CharacterSeriesTermination.Chosen cs ∧
      CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage cs) ∧
      (letI := (WholeCharacterIntersection.stage cs).group;
        (𝟙 (WholeCharacterIntersection.stage cs).object) = 1) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p q : X ⟶ centralElementaryObject G),
        (∀ χ ∈ cs, p ≫ χ.1 = q ≫ χ.1) ↔ p = q) := by
  let E := centralElementaryObject G
  letI : Algebra.FiniteType κ (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing E) :=
    Algebra.FiniteType.isNoetherianRing κ _
  obtain ⟨cs,hc,he,ht⟩ := CharacterSeriesTermination.exists_terminal (G := E) (by
    intro cs he hn
    obtain ⟨χ,hχ,hproper,hnext⟩ :=
      centralCharacterIntersection_exists_extending_cut G hG cs he hn
    exact ⟨χ,hχ,hnext⟩)
  exact ⟨cs,hc,he,ht,CharacterSeriesTermination.terminal_separates cs ht⟩
end LocalDensityMass.AffineCenter
