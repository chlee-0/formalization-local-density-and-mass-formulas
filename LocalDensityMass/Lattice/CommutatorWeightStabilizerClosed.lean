import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SchemeSubspaceClosedLifts
import LocalDensityMass.Lattice.CommutatorWeightAction

/-! The same old weight stabilizer is cut out by whole coefficient equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance closedWeightGroup : GrpObj (closureObject G) := closureGroup G
local instance closedWeightInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance closedWeightAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance closedWeightCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)

/-- Closed coefficient scheme of same whole eigenspace. -/
abbrev weightStabilizerClosedObject (a : derivedWeights G b r) := subspaceClosedObject G b r (characterSpace (closureObject G) b ρ a.val)

def weightStabilizerClosedInclusion (a : derivedWeights G b r) :
    weightStabilizerClosedObject G b r a ⟶ G := subspaceClosedInclusion G b r (characterSpace (closureObject G) b ρ a.val)

theorem weightStabilizerClosedInclusion_closed (a : derivedWeights G b r) :
    IsClosedImmersion (weightStabilizerClosedInclusion G b r a).left :=
  subspaceClosedInclusion_closed G b r (characterSpace (closureObject G) b ρ a.val)

/-- Closed subset of same ambient scheme G. -/
def weightStabilizerClosedSet (a : derivedWeights G b r) : Set G.left := subspaceClosedSet G b r (characterSpace (closureObject G) b ρ a.val)

theorem weightStabilizerClosedSet_isClosed (a : derivedWeights G b r) :
    IsClosed (weightStabilizerClosedSet G b r a) := subspaceClosedSet_isClosed G b r (characterSpace (closureObject G) b ρ a.val)

/-- Exact point membership, not a supplied stabilizer polynomial certificate. -/
theorem weightStabilizerClosedSet_point_iff (a : derivedWeights G b r) (g : affine (A := k) k ⟶ G) :
    g.left (IsLocalRing.closedPoint k) ∈ weightStabilizerClosedSet G b r a ↔
      g ∈ weightStabilizer G b r a :=
  (subspaceClosedSet_point_iff G b r (characterSpace (closureObject G) b ρ a.val) g).trans (mem_weightStabilizer_iff_space G b r a g).symm

/-- Same old point subgroup is exactly the closed-scheme inclusion image. -/
theorem weightStabilizerClosed_lift_iff (a : derivedWeights G b r) (g : affine (A := k) k ⟶ G) :
    (∃ q : affine (A := k) k ⟶ weightStabilizerClosedObject G b r a,
      q ≫ weightStabilizerClosedInclusion G b r a = g) ↔ g ∈ weightStabilizer G b r a :=
  (subspaceClosed_lift_iff G b r (characterSpace (closureObject G) b ρ a.val) k g).trans
    ((subspaceIdeal_field_map_iff G b r (characterSpace (closureObject G) b ρ a.val) g).trans (mem_weightStabilizer_iff_space G b r a g).symm)

/-- Closed subset and finite index are now together.
The connected-stabilizer conclusion still needs a geometric argument. -/
theorem weightStabilizer_closed_finiteIndex (a : derivedWeights G b r) :
    ∃ Z : Set G.left, IsClosed Z ∧
      (∀ g : affine (A := k) k ⟶ G, g.left (IsLocalRing.closedPoint k) ∈ Z ↔ g ∈ weightStabilizer G b r a) ∧
      (weightStabilizer G b r a).FiniteIndex :=
  ⟨weightStabilizerClosedSet G b r a,weightStabilizerClosedSet_isClosed G b r a,
    weightStabilizerClosedSet_point_iff G b r a,weightStabilizer_finiteIndex G b r a⟩
end LocalDensityMass.CommutatorWords
