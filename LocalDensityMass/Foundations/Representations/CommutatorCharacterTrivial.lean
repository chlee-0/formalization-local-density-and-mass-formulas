import LocalDensityMass.Foundations.Representations.CommutatorCharacterPower
import LocalDensityMass.Foundations.Representations.IntegralCharacterTorsion

/-! Same simple-case C character is1 in the whole coordinate ring.
No quotient-defined DG comparison,weight existence or general16.30 is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct commutatorElement
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance trivialCharacterGroup : GrpObj (closureObject G) := closureGroup G
local instance trivialCharacterInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance trivialCharacterAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance trivialCharacterCoordinateGroup : GrpObj (affine (A := k) (coordinateRing (closureObject G))) :=
  AffineFieldFlat.coordinateGroup (closureObject G)
local instance trivialCharacterCoalgebra : Coalgebra k (coordinateRing (closureObject G)) := representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)

/-- The whole coordinate character satisfies its dimension power. -/
theorem simple_character_coordinate_pow
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) : (a.val.val)^n = 1 := by
  letI := closure_integral G
  letI := (closure_geometry G).2.1
  letI : Algebra.FiniteType k (coordinateRing (closureObject G)) := ComponentAffine.globalFiniteType _
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
  intro ε
  rw [map_sub,map_pow,map_one,simple_character_algebra_point_pow G b r hsimple a ε,sub_self]

/-- Positive finite image on same integral C and counit force whole character1. -/
theorem simple_character_eq_one
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) : a.val.val = 1 := by
  letI := closure_integral G
  exact IntegralCharacterTorsion.eq_one_of_pow a.val.val (dimension_pos_of_weight G b r a)
    (simple_character_coordinate_pow G b r hsimple a)
    (AffineEtaleReduction.counit (A := k) (coordinateRing (closureObject G)))
    (coordinateCharacter_laws (closureObject G) a.val).2

/-- Same C action is identity on every scalar receiver,including zero/nonreduced. -/
theorem simple_derived_action_eq_one
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ closureObject G) : operators (closureObject G) b ρ T p = 1 := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c v =>
    have h := simple_derivedWeight_all_scalar G b r hsimple a v T p c
    rw [simple_character_eq_one G b r hsimple a,map_one,mul_one] at h
    exact h

/-- Ambient operators kill same whole C inclusion on every scalar point. -/
theorem simple_derived_inclusion_action_eq_one
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ closureObject G) : operators G b r T (p ≫ closureInclusion G) = 1 := by
  rw [← restrictRepresentation_operators b r (closureInclusion G)]
  exact simple_derived_action_eq_one G b r hsimple a T p

/-- Entire restricted coaction is trivial on the vector space. -/
theorem simple_derived_coaction_trivial
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (v : V) : coaction (closureObject G) b ρ v = v ⊗ₜ[k] 1 := by
  have hv : v ∈ characterSpace (closureObject G) b ρ a.val := by
    rw [simple_derivedWeight_eq_top G b r hsimple a]
    trivial
  rw [(mem_characterSpace _ b ρ a.val v).mp hv,simple_character_eq_one G b r hsimple a]
/-- The whole commutator family gives commuting ambient operators on every scalar algebra. -/
theorem simple_ambient_operators_commute
    (hsimple : ∀ S : Submodule k V, CoactionInvariants.Stable (coaction G b r) S → S = ⊥ ∨ S = ⊤)
    (a : derivedWeights G b r) (T : Type u) [CommRing T] [Algebra k T]
    (p q : affine (A := k) T ⟶ G) : Commute (operators G b r T p) (operators G b r T q) := by
  have hc := simple_derived_inclusion_action_eq_one G b r hsimple a T (commutatorLift G p q)
  rw [commutatorLift_triangle] at hc
  let f := (operators G b r T).toHomUnits
  have hu : f ⁅p,q⁆ = 1 := Units.ext hc
  rw [map_commutatorElement] at hu
  have he := commutatorElement_eq_one_iff_mul_comm.mp hu
  exact congrArg (fun u : (Module.End T (T ⊗[k] V))ˣ => u.val) he
end LocalDensityMass.CommutatorWords
