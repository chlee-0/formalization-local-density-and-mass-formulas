import LocalDensityMass.Foundations.FlagVarieties.Families.Subspace
import LocalDensityMass.Foundations.Representations.SolvableRepresentationLine
import LocalDensityMass.Foundations.Representations.SimpleSubspaceRepresentation
import LocalDensityMass.Foundations.GroupSchemes.CommutatorImageLine
import LocalDensityMass.Foundations.Representations.CommutatorCharacterTrivial
import LocalDensityMass.Lattice.QuotientBorelConnectedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.StabilizerClosed
import LocalDensityMass.Lattice.QuotientBorelWeightTransport
import LocalDensityMass.Lattice.QuotientBorelDerivedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.DerivedGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Borel Lie--Kolchin character lines and whole-coaction flags. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory Module
open scoped CategoryTheory.MonObj commutatorElement TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance solvableSource_subspaceSource_imageSource_trivialCharacterBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance solvableSource_subspaceSource_imageSource_sourceTrivialCharacterBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance solvableSource_subspaceSource_imageSource_sourceTrivialCharacterBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance solvableSource_subspaceSource_imageSource_sourceTrivialCharacterBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance solvableSource_subspaceSource_imageSource_sourceTrivialCharacterBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

local instance solvableBorelPoints (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (X ⟶ (L.quotientFieldBorel D m hm K).object) :=
  (L.quotientFieldBorel D m hm K).series.points X
local instance solvableCoordinates : GrpObj (AffineEtaleReduction.affine (A := K)
    (SchemeLinear.coordinateRing (L.quotientFieldBorel D m hm K).object)) :=
  AffineFieldFlat.coordinateGroup _

/-- Borel character line, with NO commutativity/simplicity/derived-weight premise. -/
theorem quotientFieldBorel_exists_character_line [Nontrivial V] :
    ∃ v : V, ∃ a : SchemeLinear.coordinateRing (L.quotientFieldBorel D m hm K).object,
      v ≠ 0 ∧ SchemeLinear.coaction _ b r v = v ⊗ₜ[K] a ∧
      AffineEtaleReduction.comultiplication (A := K) _ a = a ⊗ₜ[K] a ∧
      AffineEtaleReduction.counit (A := K) _ a = 1 :=
  SchemeLinear.solvable_exists_character_line _ b r

/-- Ambient character retains every scalar equation,including zero/nonreduced. -/
theorem quotientFieldBorel_exists_all_scalar_line [Nontrivial V] :
    ∃ v : V, ∃ a : SchemeLinear.coordinateRing (L.quotientFieldBorel D m hm K).object,
      v ≠ 0 ∧ SchemeLinear.coaction _ b r v = v ⊗ₜ[K] a ∧
      AffineEtaleReduction.comultiplication (A := K) _ a = a ⊗ₜ[K] a ∧
      AffineEtaleReduction.counit (A := K) _ a = 1 ∧
      ∀ (T : Type u) [CommRing T] [Algebra K T]
        (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object) (t : T),
        SchemeLinear.operators _ b r T p (t ⊗ₜ[K] v) =
          (t * AffineEtaleReduction.coordinates _
            (p ≫ (ComponentAffine.globalIso (L.quotientFieldBorel D m hm K).object).hom) a) ⊗ₜ[K] v :=
  SchemeLinear.solvable_exists_all_scalar_line _ b r

/-- Complete finite whole-coaction character flag;zero V/empty bases included. -/
theorem quotientFieldBorel_character_flag :
    CoactionInvariants.hasCharacterFlag (SchemeLinear.coaction _ b r) ⊥ :=
  SchemeLinear.solvable_character_flag _ b r

/-- Exact simple dimension1, without an input derived weight. -/
theorem quotientFieldBorel_simple_finrank [Nontrivial V]
    (hsimple : ∀ S : Submodule K V,CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S → S = ⊥ ∨ S = ⊤) :
    Module.finrank K V = 1 :=
  SchemeLinear.solvable_simple_finrank _ b r hsimple
end LocalDensityMass.BasedLattice
