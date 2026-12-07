import LocalDensityMass.Lattice.CommutatorConnectedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.StabilizerClosed
import LocalDensityMass.Lattice.QuotientBorelWeightTransport
import LocalDensityMass.Lattice.QuotientBorelDerivedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.DerivedGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Finite closed cosets and whole ambient stability on same Borel. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance connectedWeightBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance connectedWeightBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance connectedWeightBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance connectedWeightBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance connectedWeightBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance connectedWeightBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance connectedWeightBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance connectedWeightBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance connectedWeightBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance connectedWeightBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance connectedWeightBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

variable (a : SchemeLinear.occurringCharacters _ b
  (L.quotientFieldBorelDerivedRepresentation D m hm K b r))

/-- Closed cosets force the same old stabilizer to be every point. -/
theorem quotientFieldBorelDerivedWeightStabilizer_eq_top :
    L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a = ⊤ :=
  CommutatorWords.weightStabilizer_eq_top _ b r a

/-- Ambient field operators preserve the entire C eigenspace. -/
theorem quotientFieldBorelDerivedWeight_field_stable
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    (SchemeLinear.characterSpace _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val).map
        (SchemeLinear.fieldAction _ b r g).toLinearMap =
      SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val :=
  CommutatorWords.derivedWeight_field_stable _ b r a g

/-- Reduced coordinates give whole universal coefficient ideal zero. -/
theorem quotientFieldBorelDerivedWeight_ideal_eq_bot :
    SchemeLinear.subspaceIdeal _ b r (SchemeLinear.characterSpace _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val) = ⊥ :=
  CommutatorWords.derivedWeight_ideal_eq_bot _ b r a

/-- Same entire C eigenspace is genuinely stable for ambient Borel coaction. -/
theorem quotientFieldBorelDerivedWeight_coaction_stable :
    CoactionInvariants.Stable (SchemeLinear.coaction _ b r)
      (SchemeLinear.characterSpace _ b
        (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val) :=
  CommutatorWords.derivedWeight_coaction_stable _ b r a

/-- Every scalar receiver retains lifts through same coefficient scheme. -/
theorem quotientFieldBorelDerivedWeight_closed_lift
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object) :
    ∃ q : AffineEtaleReduction.affine (A := K) T ⟶
        L.quotientFieldBorelWeightStabilizerClosedObject D m hm K b r a,
      q ≫ L.quotientFieldBorelWeightStabilizerClosedInclusion D m hm K b r a = p :=
  CommutatorWords.derivedWeight_closed_lift _ b r a T p
/-- Whole-subspace simplicity implies same occurring eigenspace equals all V. -/
theorem quotientFieldBorelSimpleDerivedWeight_eq_top
    (hsimple : ∀ S : Submodule K V, CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S → S = ⊥ ∨ S = ⊤) :
    SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val = ⊤ :=
  CommutatorWords.simple_derivedWeight_eq_top _ b r hsimple a

/-- In the explicit simple case,every scalar C operator is the same character homothety. -/
theorem quotientFieldBorelSimpleDerivedWeight_all_scalar
    (hsimple : ∀ S : Submodule K V, CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S → S = ⊥ ∨ S = ⊤)
    (v : V) (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ L.quotientFieldBorelWordClosure D m hm K) (c : T) :
    SchemeLinear.operators _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) T p (c ⊗ₜ[K] v) =
      (c * AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K))
        (p ≫ (ComponentAffine.globalIso (L.quotientFieldBorelWordClosure D m hm K)).hom) a.val.val) ⊗ₜ[K] v :=
  CommutatorWords.simple_derivedWeight_all_scalar _ b r hsimple a v T p c
end LocalDensityMass.BasedLattice
