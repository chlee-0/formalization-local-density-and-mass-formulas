import LocalDensityMass.Foundations.FlagVarieties.PrescribedCharacterFlag
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter
import LocalDensityMass.Foundations.FlagVarieties.Families.SolvableFlags

/-! Milne 17.9: a complete character flag through the same Chevalley
line, in its same represented carrier. No flag scheme or orbit
closedness is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance prescribedFlagCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance prescribedFlagCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance prescribedFlagCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance prescribedFlagFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance prescribedFlagFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance prescribedFlagFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]

local instance prescribedFlagBorelFT :
    LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance
local instance prescribedFlagBorelSolvable (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (X ⟶ (L.quotientFieldBorel D m hm K).object) :=
  (L.quotientFieldBorel D m hm K).series.points X

/-- Restrict the same Chevalley representation to the same Borel. -/
def quotientFieldBorelFlagRepresentation : SchemeLinear.Representation
    (L.quotientFieldBorel D m hm K).object
    (L.quotientFieldBorelLineBasis D m hm K) :=
  SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorel D m hm K).inclusion

/-- Every scheme preserves the prescribed line under this restriction. -/
theorem quotientFieldBorelFlagRepresentation_line_preserved
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    ∃ c : NaiveOrthogonal.globalRing X,
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K) X h).matrix.mulVec
        (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) =
      c • PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K) := by
  simpa only [quotientFieldBorelFlagRepresentation,RepresentationOrbit.arrays,
    SchemeLinear.restrictRepresentation,Category.assoc] using
    L.quotientFieldBorelLine_preserved D m hm K X h

/-- The Chevalley vector has a whole pure Borel coaction. -/
theorem quotientFieldBorelFlagRepresentation_line_pure :
    ∃ a : SchemeLinear.coordinateRing (L.quotientFieldBorel D m hm K).object,
      SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K)
        (L.quotientFieldBorelLineVector D m hm K) =
      L.quotientFieldBorelLineVector D m hm K ⊗ₜ[K] a :=
  SchemeLinear.pure_coaction_of_scheme_line _ _ _ _
    (L.quotientFieldBorelFlagRepresentation_line_preserved D m hm K)

/-- The same Chevalley line is genuinely coaction-stable. -/
theorem quotientFieldBorelFlagRepresentation_line_stable :
    CoactionInvariants.Stable
      (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K))
      (L.quotientFieldBorelLine D m hm K) := by
  obtain ⟨a,ha⟩ := L.quotientFieldBorelFlagRepresentation_line_pure D m hm K
  exact CoactionInvariants.span_stable_of_pure _ _ a ha

/-- A complete flag ABOVE the prescribed line, including dim V=1. -/
theorem quotientFieldBorel_character_flag_from_chevalley :
    CoactionInvariants.hasCharacterFlag
      (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K))
      (L.quotientFieldBorelLine D m hm K) :=
  SchemeLinear.solvable_character_flag_from _ _ _ _
    (L.quotientFieldBorelFlagRepresentation_line_stable D m hm K)

/-- The complete flag STARTS with zero and the same Chevalley line.
Every successive quotient has the entire one-dimensional character equation. -/
theorem quotientFieldBorel_character_flag_through_chevalley :
    ∃ tail : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)),
      (⊥ :: L.quotientFieldBorelLine D m hm K :: tail).IsChain
        (CoactionInvariants.characterStep
          (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
            (L.quotientFieldBorelFlagRepresentation D m hm K))) ∧
      (⊥ :: L.quotientFieldBorelLine D m hm K :: tail).getLast? = some ⊤ ∧
      ∀ W ∈ (⊥ :: L.quotientFieldBorelLine D m hm K :: tail),
        CoactionInvariants.Stable
          (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
            (L.quotientFieldBorelFlagRepresentation D m hm K)) W := by
  obtain ⟨a,ha⟩ := L.quotientFieldBorelFlagRepresentation_line_pure D m hm K
  exact SchemeLinear.solvable_character_flag_through_line _ _ _ _
    (L.quotientFieldBorelLineVector_ne_zero D m hm K) a ha

/-- A chosen list of subspaces, starting with the same line. -/
def quotientFieldBorelChevalleyFlagTail :
    List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  Classical.choose (L.quotientFieldBorel_character_flag_through_chevalley D m hm K)

/-- The full flag, with zero and the prescribed line as its first two members. -/
def quotientFieldBorelChevalleyFlag :
    List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  ⊥ :: L.quotientFieldBorelLine D m hm K ::
    L.quotientFieldBorelChevalleyFlagTail D m hm K

theorem quotientFieldBorelChevalleyFlag_chain :
    (L.quotientFieldBorelChevalleyFlag D m hm K).IsChain
      (CoactionInvariants.characterStep
        (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelFlagRepresentation D m hm K))) :=
  (Classical.choose_spec
    (L.quotientFieldBorel_character_flag_through_chevalley D m hm K)).1

theorem quotientFieldBorelChevalleyFlag_last :
    (L.quotientFieldBorelChevalleyFlag D m hm K).getLast? = some ⊤ :=
  (Classical.choose_spec
    (L.quotientFieldBorel_character_flag_through_chevalley D m hm K)).2.1

theorem quotientFieldBorelChevalleyFlag_stable
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hW : W ∈ L.quotientFieldBorelChevalleyFlag D m hm K) :
    CoactionInvariants.Stable
      (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K)) W :=
  (Classical.choose_spec
    (L.quotientFieldBorel_character_flag_through_chevalley D m hm K)).2.2 W hW

/-- Every successive step retains its whole quotient equation over
every algebra, including zero rings and nilpotents. -/
theorem quotientFieldBorelChevalleyFlag_step_all_scalar
    (S W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hS : S ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (hstep : CoactionInvariants.characterStep
      (SchemeLinear.coaction _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelFlagRepresentation D m hm K)) S W) :
    ∃ a : SchemeLinear.coordinateRing (L.quotientFieldBorel D m hm K).object,
      ∀ (T : Type u) [CommRing T] [Algebra K T]
        (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object)
        (c : T) (x : L.quotientFieldBorelLineIndex D m hm K → K), x ∈ W →
        TensorProduct.AlgebraTensorModule.lTensor T T S.mkQ
          (SchemeLinear.operators _ (L.quotientFieldBorelLineBasis D m hm K)
            (L.quotientFieldBorelFlagRepresentation D m hm K) T p (c ⊗ₜ[K] x)) =
          (c * AffineEtaleReduction.coordinates _
            (p ≫ (ComponentAffine.globalIso (L.quotientFieldBorel D m hm K).object).hom) a)
              ⊗ₜ[K] S.mkQ x :=
  SchemeLinear.character_step_all_scalar _ _ _ S W
    (L.quotientFieldBorelChevalleyFlag_stable D m hm K S hS) hstep
end LocalDensityMass.BasedLattice
