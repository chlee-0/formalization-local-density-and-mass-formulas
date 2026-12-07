import LocalDensityMass.Lattice.CommutatorWeightStabilizerClosed
import LocalDensityMass.Lattice.QuotientBorelWeightTransport
import LocalDensityMass.Lattice.QuotientBorelDerivedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.DerivedGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Closed coefficient scheme of same Borel whole-weight stabilizer. -/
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
local instance stabilizerBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance stabilizerBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance stabilizerBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance stabilizerBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance stabilizerBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance stabilizerBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance stabilizerBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance stabilizerBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance stabilizerBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance stabilizerBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance stabilizerBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

variable (a : SchemeLinear.occurringCharacters _ b
  (L.quotientFieldBorelDerivedRepresentation D m hm K b r))

/-- Quotient scheme in the Borel coordinates. -/
abbrev quotientFieldBorelWeightStabilizerClosedObject :=
  CommutatorWords.weightStabilizerClosedObject (L.quotientFieldBorel D m hm K).object b r a

def quotientFieldBorelWeightStabilizerClosedInclusion :
    L.quotientFieldBorelWeightStabilizerClosedObject D m hm K b r a ⟶
      (L.quotientFieldBorel D m hm K).object :=
  CommutatorWords.weightStabilizerClosedInclusion _ b r a

theorem quotientFieldBorelWeightStabilizerClosedInclusion_closed :
    IsClosedImmersion (L.quotientFieldBorelWeightStabilizerClosedInclusion D m hm K b r a).left :=
  CommutatorWords.weightStabilizerClosedInclusion_closed _ b r a

/-- Closed subset of same Borel, with coefficient equations. -/
def quotientFieldBorelWeightStabilizerClosedSet :
    Set (L.quotientFieldBorel D m hm K).object.left :=
  CommutatorWords.weightStabilizerClosedSet _ b r a

theorem quotientFieldBorelWeightStabilizerClosedSet_isClosed :
    IsClosed (L.quotientFieldBorelWeightStabilizerClosedSet D m hm K b r a) :=
  CommutatorWords.weightStabilizerClosedSet_isClosed _ b r a

/-- Exact old point subgroup, not a changed stabilizer definition. -/
theorem quotientFieldBorelWeightStabilizerClosedSet_point_iff
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    g.left (IsLocalRing.closedPoint K) ∈ L.quotientFieldBorelWeightStabilizerClosedSet D m hm K b r a ↔
      g ∈ L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a :=
  CommutatorWords.weightStabilizerClosedSet_point_iff _ b r a g

/-- Rational points factor through closed inclusion iff in same H. -/
theorem quotientFieldBorelWeightStabilizerClosed_lift_iff
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    (∃ q : AffineEtaleReduction.affine (A := K) K ⟶
        L.quotientFieldBorelWeightStabilizerClosedObject D m hm K b r a,
      q ≫ L.quotientFieldBorelWeightStabilizerClosedInclusion D m hm K b r a = g) ↔
      g ∈ L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a :=
  CommutatorWords.weightStabilizerClosed_lift_iff _ b r a g

/-- Zariski closedness and finite index, with neither as a premise. -/
theorem quotientFieldBorelWeightStabilizer_closed_finiteIndex :
    ∃ Z : Set (L.quotientFieldBorel D m hm K).object.left, IsClosed Z ∧
      (∀ g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object,
        g.left (IsLocalRing.closedPoint K) ∈ Z ↔
          g ∈ L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a) ∧
      (L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a).FiniteIndex :=
  CommutatorWords.weightStabilizer_closed_finiteIndex _ b r a

/-- Every scalar receiver retains both whole forward/inverse annihilator equations. -/
theorem quotientFieldBorelWeightStabilizerClosed_test_lift_iff
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object) :
    (∃ q : AffineEtaleReduction.affine (A := K) T ⟶
        L.quotientFieldBorelWeightStabilizerClosedObject D m hm K b r a,
      q ≫ L.quotientFieldBorelWeightStabilizerClosedInclusion D m hm K b r a = p) ↔
    ∀ (d : Bool)
      (v : SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val)
      (φ : (SchemeLinear.characterSpace _ b
        (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val).dualAnnihilator),
      FiniteCoordinateSubcomodule.slice φ.val
        (SchemeLinear.operators _ b r T (SchemeLinear.directionPoint _ p d) (1 ⊗ₜ[K] v.val)) = 0 :=
  SchemeLinear.subspaceClosed_lift_iff_coefficients _ b r _ T p
end LocalDensityMass.BasedLattice
