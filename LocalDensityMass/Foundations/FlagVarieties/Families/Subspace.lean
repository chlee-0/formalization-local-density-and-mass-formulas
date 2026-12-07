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

/-! Whole-stable Borel subrepresentations and simple subspaces. -/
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
local instance subspaceSource_imageSource_trivialCharacterBorelCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance subspaceSource_imageSource_trivialCharacterBorelCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance subspaceSource_imageSource_trivialCharacterBorelCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance subspaceSource_imageSource_trivialCharacterBorelFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance subspaceSource_imageSource_trivialCharacterBorelFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance subspaceSource_imageSource_trivialCharacterBorelFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance subspaceSource_imageSource_trivialCharacterBorelBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance



local instance subspaceSource_imageSource_sourceTrivialCharacterBorelGroup : GrpObj (L.quotientFieldBorelWordClosure D m hm K) :=
  L.quotientFieldBorelWordClosureGroup D m hm K
local instance subspaceSource_imageSource_sourceTrivialCharacterBorelInclusion :
    IsMonHom (L.quotientFieldBorelWordClosureInclusion D m hm K) :=
  L.quotientFieldBorelWordClosureInclusion_isMonHom D m hm K


local instance subspaceSource_imageSource_sourceTrivialCharacterBorelAffine : IsAffine
    (L.quotientFieldBorelWordClosure D m hm K).left :=
  (L.quotientFieldBorelWordClosure_geometry D m hm K).1

local instance subspaceSource_imageSource_sourceTrivialCharacterBorelCoalgebra : Coalgebra K
    (SchemeLinear.coordinateRing (L.quotientFieldBorelWordClosure D m hm K)) :=
  SchemeLinear.representationCoordinateCoalgebra _

variable {V : Type u} [AddCommGroup V] [Module K V] {d : ℕ}
  (b : Module.Basis (Fin d) K V)
  (r : SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object b)

variable (S : Submodule K V) (hS : CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S)

/-- The same whole-stable subspace has an Borel representation. -/
def quotientFieldBorelSubspaceRepresentation {e : ℕ} (c : Module.Basis (Fin e) K S) :
    SchemeLinear.Representation (L.quotientFieldBorel D m hm K).object c :=
  SchemeLinear.subspaceRepresentation _ b r S hS c

/-- The entire coaction inclusion triangle for this subspace. -/
theorem quotientFieldBorelSubspace_coaction {e : ℕ} (c : Module.Basis (Fin e) K S) (v : S) :
    TensorProduct.map S.subtype LinearMap.id
      (SchemeLinear.coaction _ c (L.quotientFieldBorelSubspaceRepresentation D m hm K b r S hS c) v) =
      SchemeLinear.coaction _ b r v :=
  SchemeLinear.subspaceRepresentation_intertwine _ b r S hS c v

/-- Every scalar operator retains the full subtype,including zero/nonreduced. -/
theorem quotientFieldBorelSubspace_all_scalar {e : ℕ} (c : Module.Basis (Fin e) K S)
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object)
    (z : T ⊗[K] S) :
    TensorProduct.AlgebraTensorModule.lTensor T T S.subtype
      (SchemeLinear.operators _ c (L.quotientFieldBorelSubspaceRepresentation D m hm K b r S hS c) T p z) =
      SchemeLinear.operators _ b r T p (TensorProduct.AlgebraTensorModule.lTensor T T S.subtype z) := by
  rw [quotientFieldBorelSubspaceRepresentation,SchemeLinear.subspaceRepresentation_operators]
  exact SchemeLinear.subspaceOperators_intertwine _ b r S hS T p z

/-- Nonzero representations produce whole-simple subrepresentations. -/
theorem quotientFieldBorel_exists_simple_subspace [Nontrivial V] :
    ∃ S : Submodule K V, ∃ hS : CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S,
      S ≠ ⊥ ∧ ∀ (e : ℕ) (c : Module.Basis (Fin e) K S),∀ U : Submodule K S,
        CoactionInvariants.Stable (SchemeLinear.coaction _ c
          (L.quotientFieldBorelSubspaceRepresentation D m hm K b r S hS c)) U →
            U = ⊥ ∨ U = ⊤ :=
  SchemeLinear.exists_simple_subspace _ b r
/-- Subspace basis and whole-simple representation are produced. -/
theorem quotientFieldBorel_exists_simple_subrepresentation [Nontrivial V] :
    ∃ S : Submodule K V, ∃ hS : CoactionInvariants.Stable (SchemeLinear.coaction _ b r) S,
      ∃ e : ℕ, ∃ c : Module.Basis (Fin e) K S,S ≠ ⊥ ∧
        ∀ U : Submodule K S,CoactionInvariants.Stable (SchemeLinear.coaction _ c
          (L.quotientFieldBorelSubspaceRepresentation D m hm K b r S hS c)) U →
            U = ⊥ ∨ U = ⊤ :=
  SchemeLinear.exists_simple_subrepresentation _ b r
end LocalDensityMass.BasedLattice
