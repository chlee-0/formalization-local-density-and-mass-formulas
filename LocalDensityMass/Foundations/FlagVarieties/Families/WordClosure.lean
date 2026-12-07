import LocalDensityMass.Foundations.GroupSchemes.ConnectedCommutatorWordClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.Existence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientKernelCentrality

/-! Finite stabilization of commutator-word kernels on the same
chosen Borel of true Q_K. No commutative-case or geometric certificate input. -/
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
local instance wordClosureCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance wordClosureCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance wordClosureCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance wordClosureFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance wordClosureFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance wordClosureFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]


local instance wordBorelFT : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
  rw [← (L.quotientFieldBorel D m hm K).inclusion.w]
  infer_instance

/-- Same Borel has OWN ONE finite whole word kernel equal to their
entire intersection, and every later word kernel is exactly that ideal. -/
theorem quotientFieldBorel_wordKernel_stabilizes : ∃ r : ℕ, 0 < r ∧
    CommutatorWords.intersection (L.quotientFieldBorel D m hm K).object =
      CommutatorWords.ideal (L.quotientFieldBorel D m hm K).object r ∧
    ∀ s : ℕ, r ≤ s →
      CommutatorWords.ideal (L.quotientFieldBorel D m hm K).object s =
        CommutatorWords.ideal (L.quotientFieldBorel D m hm K).object r :=
  CommutatorWords.exists_positive_stable_kernel _

/-- Gamma quotient and closed inclusion, without
claiming derived group structure before its missing diagrams are proved. -/
def quotientFieldBorelWordClosure :=
  CommutatorWords.closureObject (L.quotientFieldBorel D m hm K).object

def quotientFieldBorelWordClosureInclusion :
    L.quotientFieldBorelWordClosure D m hm K ⟶ (L.quotientFieldBorel D m hm K).object :=
  CommutatorWords.closureInclusion _

theorem quotientFieldBorelWordClosure_closed :
    IsClosedImmersion (L.quotientFieldBorelWordClosureInclusion D m hm K).left :=
  CommutatorWords.closure_closed _

theorem quotientFieldBorelWordClosure_integral :
    IsIntegral (L.quotientFieldBorelWordClosure D m hm K).left :=
  CommutatorWords.closure_integral _

theorem quotientFieldBorelWordClosure_geometry :
    IsAffine (L.quotientFieldBorelWordClosure D m hm K).left ∧
    LocallyOfFiniteType (L.quotientFieldBorelWordClosure D m hm K).hom ∧
    IsIntegral (L.quotientFieldBorelWordClosure D m hm K).left :=
  CommutatorWords.closure_geometry _

/-- Every finite word factors through that same closed object,
with the entire word morphism recovered. -/
theorem quotientFieldBorelWordClosure_word (r : ℕ) :
    CommutatorWords.wordFactor (L.quotientFieldBorel D m hm K).object r ≫
      L.quotientFieldBorelWordClosureInclusion D m hm K =
        CommutatorWords.word (L.quotientFieldBorel D m hm K).object r :=
  CommutatorWords.wordFactor_triangle _ r

/-- One finite word factor has injective whole coordinate map. -/
theorem quotientFieldBorelWordClosure_dense_word : ∃ r : ℕ,
    Function.Injective (CommutatorWords.wordFactorCoordinates
      (L.quotientFieldBorel D m hm K).object r) :=
  CommutatorWords.exists_injective_wordFactor _
end LocalDensityMass.BasedLattice
