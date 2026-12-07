import LocalDensityMass.Lattice.CommutatorWeightPermutation
import Mathlib.GroupTheory.Index

/-! Finite permutation action and finite-index whole-eigenspace stabilizers.
No Zariski closedness or connected-stabilizer conclusion is asserted here. -/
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
local instance weightActionGroup : GrpObj (closureObject G) := closureGroup G
local instance weightActionInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance weightActionAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance weightActionCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)
local notation "δ" => coaction (closureObject G) b ρ

theorem transportWeight_one (a : derivedWeights G b r) : transportWeight G b r 1 a = a := by
  apply Subtype.ext
  let v := weightVector G b r a
  have hv := weightVector_spec G b r a
  have h := transportWeight_mem G b r 1 a v hv.1
  have he : fieldAction G b r 1 v = v := by
    change fieldOperators G b r 1 v = v
    rw [map_one]
    rfl
  rw [he] at h
  exact CharacterCoaction.character_unique δ _ _ v hv.2 h hv.1

/-- Group multiplication gives the permutation order. -/
theorem transportWeight_mul (g h : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    transportWeight G b r (g*h) a = transportWeight G b r g (transportWeight G b r h a) := by
  apply Subtype.ext
  let v := weightVector G b r a
  have hv := weightVector_spec G b r a
  let w := fieldAction G b r g (fieldAction G b r h v)
  have hw : w ≠ 0 := (fieldAction G b r g).map_ne_zero_iff.mpr
    ((fieldAction G b r h).map_ne_zero_iff.mpr hv.2)
  have hl := transportWeight_mem G b r (g*h) a v hv.1
  have he : fieldAction G b r (g*h) v = w :=
    LinearMap.congr_fun ((fieldOperators G b r).map_mul g h) v
  rw [he] at hl
  have hr := transportWeight_mem G b r g (transportWeight G b r h a)
    (fieldAction G b r h v) (transportWeight_mem G b r h a v hv.1)
  exact CharacterCoaction.character_unique δ _ _ w hw hl hr

/-- Hom to permutations of the finite occurring-weight type. -/
def weightAction : (affine (A := k) k ⟶ G) →* Equiv.Perm (derivedWeights G b r) where
  toFun := weightPermutation G b r
  map_one' := Equiv.ext (transportWeight_one G b r)
  map_mul' g h := Equiv.ext (transportWeight_mul G b r g h)

/-- The field-point stabilizer of a whole occurring weight. -/
def weightStabilizer (a : derivedWeights G b r) : Subgroup (affine (A := k) k ⟶ G) where
  carrier := {g | transportWeight G b r g a = a}
  one_mem' := transportWeight_one G b r a
  mul_mem' := by
    intro g h hg hh
    change transportWeight G b r (g*h) a = a
    rw [transportWeight_mul,hh,hg]
  inv_mem' := by
    intro g hg
    have he := transportWeight_inv G b r g a
    change transportWeight G b r g a = a at hg
    rwa [hg] at he

/-- Finite index is derived from the finite permutation image. -/
theorem weightStabilizer_finiteIndex (a : derivedWeights G b r) :
    (weightStabilizer G b r a).FiniteIndex := by
  letI : Finite (derivedWeights G b r) := occurringCharacters_finite _ b ρ
  letI : (weightAction G b r).ker.FiniteIndex := Subgroup.finiteIndex_ker _
  apply Subgroup.finiteIndex_of_le (H := (weightAction G b r).ker)
  intro g hg
  have he : weightAction G b r g = 1 := MonoidHom.mem_ker.mp hg
  change weightAction G b r g a = a
  rw [he]
  rfl

/-- Fixing the weight is exactly stabilizing its entire eigenspace. -/
theorem mem_weightStabilizer_iff_space (a : derivedWeights G b r) (g : affine (A := k) k ⟶ G) :
    g ∈ weightStabilizer G b r a ↔
      (characterSpace (closureObject G) b ρ a.val).map (fieldAction G b r g).toLinearMap =
        characterSpace (closureObject G) b ρ a.val := by
  rw [weightPermutation_space]
  constructor
  · intro h
    change transportWeight G b r g a = a at h
    rw [show weightPermutation G b r g a = a from h]
  · intro h
    change transportWeight G b r g a = a
    apply Subtype.ext
    let v := weightVector G b r a
    have hv := weightVector_spec G b r a
    have ht : v ∈ characterSpace (closureObject G) b ρ (weightPermutation G b r g a).val := by
      rw [h]
      exact hv.1
    exact CharacterCoaction.character_unique δ _ _ v hv.2 ht hv.1
end LocalDensityMass.CommutatorWords
