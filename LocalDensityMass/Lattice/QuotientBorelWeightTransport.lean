import LocalDensityMass.Lattice.CommutatorWeightAction
import LocalDensityMass.Lattice.QuotientBorelDerivedWeights
import LocalDensityMass.Foundations.FlagVarieties.Families.DerivedGroup
import LocalDensityMass.Foundations.FlagVarieties.Families.WordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Normal-conjugation transport on same chosen Borel commutator quotient. -/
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
local instance transportBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance transportBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance transportBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance transportBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance transportBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance transportBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance transportBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance transportBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance transportBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance transportBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance transportBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

/-- Inner scheme automorphism of same old commutator quotient. -/
def quotientFieldBorelDerivedConjugationIso
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    L.quotientFieldBorelWordClosure D m hm K ≅ L.quotientFieldBorelWordClosure D m hm K :=
  CommutatorWords.conjugationIso _ g

/-- Both group-map diagrams for the inner automorphism. -/
theorem quotientFieldBorelDerivedConjugation_isMonHom
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    IsMonHom (L.quotientFieldBorelDerivedConjugationIso D m hm K g).hom :=
  CommutatorWords.conjugationBy_isMonHom _ g

/-- Whole C-coaction transports by conjugation pullback. -/
theorem quotientFieldBorelDerived_coaction_transport
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object)
    (v : V) (a : SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K))
    (hv : SchemeLinear.coaction _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r) v = v ⊗ₜ[K] a) :
    SchemeLinear.coaction _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r)
      (SchemeLinear.fieldOperators _ b r g v) =
        SchemeLinear.fieldOperators _ b r g v ⊗ₜ[K]
          (NaiveOrthogonal.globalPullback
            (L.quotientFieldBorelDerivedConjugationIso D m hm K g⁻¹).hom) a :=
  CommutatorWords.conjugation_pure_coaction _ b r g v a hv

/-- Permutation of the finite occurring-character type. -/
def quotientFieldBorelDerivedWeightPermutation
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    Equiv.Perm (SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :=
  CommutatorWords.weightPermutation _ b r g

/-- Every character coefficient retains the chi(g^-1 n g) formula. -/
theorem quotientFieldBorelDerivedWeightPermutation_value
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object)
    (a : SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :
    (L.quotientFieldBorelDerivedWeightPermutation D m hm K b r g a).val.val =
      (NaiveOrthogonal.globalPullback
        (L.quotientFieldBorelDerivedConjugationIso D m hm K g⁻¹).hom) a.val.val :=
  CommutatorWords.transportWeight_value _ b r g a

/-- Both entire eigenspaces correspond under the field action. -/
theorem quotientFieldBorelDerivedWeightPermutation_space
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object)
    (a : SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :
    (SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val).map
      (SchemeLinear.fieldAction _ b r g).toLinearMap =
        SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r)
          (L.quotientFieldBorelDerivedWeightPermutation D m hm K b r g a).val :=
  CommutatorWords.weightPermutation_space _ b r g a
/-- Group action on the finite occurring-weight type. -/
def quotientFieldBorelDerivedWeightAction :
    (AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) →*
      Equiv.Perm (SchemeLinear.occurringCharacters _ b
        (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :=
  CommutatorWords.weightAction _ b r

/-- Base-field point subgroup stabilizing the entire chosen weight. -/
def quotientFieldBorelDerivedWeightStabilizer
    (a : SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :
    Subgroup (AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :=
  CommutatorWords.weightStabilizer _ b r a

/-- Finite index is DERIVED;no index/finiteness/stabilizer certificate is supplied. -/
theorem quotientFieldBorelDerivedWeightStabilizer_finiteIndex
    (a : SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r)) :
    (L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a).FiniteIndex :=
  CommutatorWords.weightStabilizer_finiteIndex _ b r a

/-- Subgroup membership is exactly whole-eigenspace stabilization. -/
theorem quotientFieldBorelDerivedWeightStabilizer_iff_space
    (a : SchemeLinear.occurringCharacters _ b
      (L.quotientFieldBorelDerivedRepresentation D m hm K b r))
    (g : AffineEtaleReduction.affine (A := K) K ⟶ (L.quotientFieldBorel D m hm K).object) :
    g ∈ L.quotientFieldBorelDerivedWeightStabilizer D m hm K b r a ↔
      (SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val).map
        (SchemeLinear.fieldAction _ b r g).toLinearMap =
          SchemeLinear.characterSpace _ b (L.quotientFieldBorelDerivedRepresentation D m hm K b r) a.val :=
  CommutatorWords.mem_weightStabilizer_iff_space _ b r a g
end LocalDensityMass.BasedLattice
