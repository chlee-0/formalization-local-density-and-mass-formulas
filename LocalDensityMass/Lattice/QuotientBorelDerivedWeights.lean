import LocalDensityMass.Foundations.Representations.RepresentationRestriction
import LocalDensityMass.Foundations.FlagVarieties.Families.DerivedGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Restriction and finite whole character eigenspaces on same
Borel commutator quotient. No commutative branch is assumed. -/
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
local instance weightBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance weightBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance weightBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance weightBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance weightBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance weightBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance weightBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance weightBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance weightBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance weightBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance weightBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

/-- The representation restricts along same old inclusion. -/
def quotientFieldBorelDerivedRepresentation :
    SchemeLinear.Representation (L.quotientFieldBorelWordClosure D m hm K) b :=
  SchemeLinear.restrictRepresentation b r
    (L.quotientFieldBorelWordClosureInclusion D m hm K)

/-- Entire restricted coaction is pullback along same inclusion. -/
theorem quotientFieldBorelDerivedRepresentation_coaction :
    SchemeLinear.coaction _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) =
      (TensorProduct.map LinearMap.id
        (NaiveOrthogonal.globalPullback
          (L.quotientFieldBorelWordClosureInclusion D m hm K)).toLinearMap).comp
            (SchemeLinear.coaction _ b r) :=
  SchemeLinear.restrictRepresentation_coaction b r _

/-- All whole character eigenspaces of same restricted action have direct sum. -/
theorem quotientFieldBorelDerivedCharacters_independent :
    iSupIndep (SchemeLinear.characterSpace _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :=
  SchemeLinear.characterSpaces_independent _ b _

/-- Finite type of occurring characters, without any diagonalizability premise.
This does not assert a nonzero weight exists before the dimension induction. -/
theorem quotientFieldBorelDerivedCharacters_finite :
    Finite (SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :=
  SchemeLinear.occurringCharacters_finite _ b _

/-- Ambient operators retain every scalar character equation on C. -/
theorem quotientFieldBorelDerivedCharacter_all_scalar
    (a : SchemeLinear.CoordinateCharacter (L.quotientFieldBorelWordClosure D m hm K))
    (v : V)
    (hv : v ∈ SchemeLinear.characterSpace _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a)
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ L.quotientFieldBorelWordClosure D m hm K)
    (c : T) :
    SchemeLinear.operators _ b r T
      (p ≫ L.quotientFieldBorelWordClosureInclusion D m hm K) (c ⊗ₜ[K] v) =
        (c * AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing _)
          (p ≫ (ComponentAffine.globalIso _).hom) a.val) ⊗ₜ[K] v := by
  have h := SchemeLinear.characterSpace_all_scalar _ b
    (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a v hv T p c
  change SchemeLinear.operators _ b
    (SchemeLinear.restrictRepresentation b r
      (L.quotientFieldBorelWordClosureInclusion D m hm K)) T p _ = _ at h
  rw [SchemeLinear.restrictRepresentation_operators] at h
  exact h
/-- Every derived-subgroup character has a unit value on every algebra. -/
theorem quotientFieldBorelDerivedCharacter_unit
    (a : SchemeLinear.CoordinateCharacter (L.quotientFieldBorelWordClosure D m hm K))
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ L.quotientFieldBorelWordClosure D m hm K) :
    IsUnit (AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing _)
      (p ≫ (ComponentAffine.globalIso _).hom) a.val) :=
  SchemeLinear.coordinateCharacter_unit _ a T p

/-- Ambient all-algebra equations characterize the entire C-eigenspace. -/
theorem quotientFieldBorelDerivedCharacter_mem_iff_all_scalar
    (a : SchemeLinear.CoordinateCharacter (L.quotientFieldBorelWordClosure D m hm K))
    (v : V) :
    v ∈ SchemeLinear.characterSpace _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a ↔
    ∀ (T : Type u) [CommRing T] [Algebra K T]
      (p : AffineEtaleReduction.affine (A := K) T ⟶ L.quotientFieldBorelWordClosure D m hm K)
      (c : T), SchemeLinear.operators _ b r T
        (p ≫ L.quotientFieldBorelWordClosureInclusion D m hm K) (c ⊗ₜ[K] v) =
      (c * AffineEtaleReduction.coordinates (SchemeLinear.coordinateRing _)
        (p ≫ (ComponentAffine.globalIso _).hom) a.val) ⊗ₜ[K] v := by
  have h := SchemeLinear.mem_characterSpace_iff_all_scalar _ b
    (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a v
  change (_ ↔ ∀ (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ L.quotientFieldBorelWordClosure D m hm K)
    (c : T), SchemeLinear.operators _ b
      (SchemeLinear.restrictRepresentation b r
        (L.quotientFieldBorelWordClosureInclusion D m hm K)) T p _ = _) at h
  simpa only [SchemeLinear.restrictRepresentation_operators] using h
end LocalDensityMass.BasedLattice
