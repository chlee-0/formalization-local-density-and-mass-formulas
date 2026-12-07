import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphChart
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagGroup

/-! Affine graph charts at every subspace of the same
Chevalley carrier. The zero section is the entire old scalar subspace,
and both operators of the whole flag group satisfy its exact finite
coefficient equations. No flag variety, projectivity or orbit theorem is inferred. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance graphChartCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance graphChartCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance graphChartCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance graphChartFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance graphChartFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance graphChartFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]

/-- The subspace chooses its complement and basis. -/
def quotientFieldSubspaceGraphBasis
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  SubspaceGraphChart.adaptedBasis W

/-- Polynomial affine chart, with both finite block dimensions. -/
abbrev quotientFieldSubspaceGraphChart
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  SubspaceGraphChart.object K (Fin (Module.finrank K W))
    (Fin (Module.finrank K (SubspaceGraphChart.complement W)))

/-- Every Scheme maps to this chart by an exact matrix equivalence. -/
def quotientFieldSubspaceGraphChartPoints
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) :=
  SubspaceGraphChart.pointEquiv (k := K) (I := Fin (Module.finrank K W))
    (J := Fin (Module.finrank K (SubspaceGraphChart.complement W))) X

/-- The whole chart family lies in the same scalar carrier. -/
def quotientFieldSubspaceGraph
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :=
  SubspaceGraphChart.scalarGraph (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates q)

/-- Distinct chart maps give distinct whole scalar subspaces. -/
theorem quotientFieldSubspaceGraph_injective
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Function.Injective (L.quotientFieldSubspaceGraph D m hm K W X) := by
  intro q z h
  apply SubspaceGraphChart.hom_ext
  exact SubspaceGraphChart.scalarGraph_injective _ _ h

/-- At every moving chart point, both operators preserve the whole
subspace exactly when these finite coefficient equations vanish. -/
theorem quotientFieldSubspaceGraph_preserves_iff
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    (∀ z ∈ L.quotientFieldSubspaceGraph D m hm K W X q,
      L.quotientFieldFlagOperator D m hm K X p d z ∈
        L.quotientFieldSubspaceGraph D m hm K W X q) ↔
    ∀ i j, SubspaceGraphChart.scalarQuotient
      (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates q)
      (L.quotientFieldFlagOperator D m hm K X p d
        (SubspaceGraphChart.scalarEmbedding
          (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X)
          (SubspaceGraphChart.coordinates q) (Pi.single i 1))) j = 0 :=
  SubspaceGraphChart.preserves_iff _ _ _ _

/-- No basis is supplied: the zero section is EXACTLY the old entire inclusion image. -/
theorem quotientFieldSubspaceGraph_zero
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    L.quotientFieldSubspaceGraph D m hm K W X (SubspaceGraphChart.point X 0) =
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) := by
  rw [quotientFieldSubspaceGraph,SubspaceGraphChart.point_coordinates]
  exact SubspaceGraphChart.adaptedBasis_scalarGraph_zero _ _

/-- Every whole flag-group point kills the finite graph coefficients
for both operators on every Scheme, including nonaffine/nonreduced/empty tests. -/
theorem quotientFieldFlagGraph_zero_coefficients
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) (hW : W ∈ s)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) (d : Bool) :
    ∀ i j, SubspaceGraphChart.scalarQuotient
      (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X) 0
      (L.quotientFieldFlagOperator D m hm K X
        (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s) d
        (SubspaceGraphChart.scalarEmbedding
          (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X)
          0 (Pi.single i 1))) j = 0 := by
  apply (SubspaceGraphChart.preserves_iff _ _ _ _).mp
  intro z hz
  change z ∈ SubspaceGraphChart.scalarGraph (SubspaceGraphChart.adaptedBasis W)
    (NaiveOrthogonal.globalRing X) 0 at hz
  dsimp only [quotientFieldSubspaceGraphBasis]
  rw [SubspaceGraphChart.adaptedBasis_scalarGraph_zero] at hz ⊢
  exact L.quotientFieldFlagClosed_preserves D m hm K s X p W hW d z hz

end LocalDensityMass.BasedLattice
