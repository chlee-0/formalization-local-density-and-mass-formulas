import LocalDensityMass.Lattice.CommutatorWeightTransport
import LocalDensityMass.Foundations.Representations.RepresentationPureCharacter
import LocalDensityMass.Foundations.Representations.FiniteSubgroupStabilizer

/-! Permutations of the finite nonzero character-weight type. -/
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
local instance permutationGroup : GrpObj (closureObject G) := closureGroup G
local instance permutationInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local instance permutationAffine : IsAffine (closureObject G).left := (closure_geometry G).1
local instance permutationCoalgebra : Coalgebra k (coordinateRing (closureObject G)) :=
  representationCoordinateCoalgebra _
local notation "ρ" => restrictRepresentation b r (closureInclusion G)
local notation "δ" => coaction (closureObject G) b ρ

abbrev derivedWeights := occurringCharacters (closureObject G) b ρ

/-- Witness chosen only from a genuinely occurring whole weight. -/
def weightVector (a : derivedWeights G b r) : V :=
  Classical.choose ((Submodule.ne_bot_iff _).mp a.property)

theorem weightVector_spec (a : derivedWeights G b r) :
    weightVector G b r a ∈ characterSpace (closureObject G) b ρ a.val ∧ weightVector G b r a ≠ 0 :=
  Classical.choose_spec ((Submodule.ne_bot_iff _).mp a.property)

/-- Invertibility of the base-field action retains a nonzero vector. -/
theorem movedWeightVector_ne_zero (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    fieldOperators G b r g (weightVector G b r a) ≠ 0 := by
  exact (fieldAction G b r g).map_ne_zero_iff.mpr (weightVector_spec G b r a).2

/-- Transported character with its pullback value. -/
def transportedCharacter (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    CoordinateCharacter (closureObject G) :=
  characterOfPure (closureObject G) b ρ
    (fieldOperators G b r g (weightVector G b r a)) (movedWeightVector_ne_zero G b r g a)
    ((NaiveOrthogonal.globalPullback (conjugationBy G g⁻¹)) a.val.val)
    (conjugation_pure_coaction G b r g (weightVector G b r a) a.val.val
      ((mem_characterSpace (closureObject G) b ρ a.val _).mp (weightVector_spec G b r a).1))

/-- Nonzero occurrence is derived from the same transported vector. -/
theorem transportedCharacter_occurs (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    characterSpace (closureObject G) b ρ (transportedCharacter G b r g a) ≠ ⊥ := by
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨fieldOperators G b r g (weightVector G b r a),?_,movedWeightVector_ne_zero G b r g a⟩
  apply (mem_characterSpace _ b ρ _ _).mpr
  exact conjugation_pure_coaction G b r g (weightVector G b r a) a.val.val
    ((mem_characterSpace _ b ρ a.val _).mp (weightVector_spec G b r a).1)

/-- The occurring-weight type is preserved. No finiteness certificate. -/
def transportWeight (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) : derivedWeights G b r :=
  ⟨transportedCharacter G b r g a,transportedCharacter_occurs G b r g a⟩

/-- No choice changes the coefficient chi(g^-1 n g). -/
theorem transportWeight_value (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    (transportWeight G b r g a).val.val =
      (NaiveOrthogonal.globalPullback (conjugationBy G g⁻¹)) a.val.val := rfl

/-- Every vector in the entire eigenspace transports, not only its witness. -/
theorem transportWeight_mem (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r)
    (v : V) (hv : v ∈ characterSpace (closureObject G) b ρ a.val) :
    fieldAction G b r g v ∈ characterSpace (closureObject G) b ρ (transportWeight G b r g a).val := by
  rw [mem_characterSpace,transportWeight_value]
  exact conjugation_pure_coaction G b r g v a.val.val ((mem_characterSpace _ b ρ a.val v).mp hv)

/-- Inverse field operators and whole-character uniqueness recover the
same weight. No nonempty-weight or faithfulness premise. -/
theorem transportWeight_inv (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    transportWeight G b r g⁻¹ (transportWeight G b r g a) = a := by
  apply Subtype.ext
  let v := weightVector G b r a
  have hv := weightVector_spec G b r a
  have h1 := transportWeight_mem G b r g a v hv.1
  have h2 := transportWeight_mem G b r g⁻¹ (transportWeight G b r g a)
    (fieldAction G b r g v) h1
  have he : fieldAction G b r g⁻¹ (fieldAction G b r g v) = v := by
    change (fieldOperators G b r g⁻¹ * fieldOperators G b r g) v = v
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  rw [he] at h2
  exact CharacterCoaction.character_unique δ _ _ v hv.2 h2 hv.1

/-- Permutation of the finite occurring-weight type. -/
def weightPermutation (g : affine (A := k) k ⟶ G) : Equiv.Perm (derivedWeights G b r) where
  toFun := transportWeight G b r g
  invFun := transportWeight G b r g⁻¹
  left_inv := transportWeight_inv G b r g
  right_inv a := by simpa only [inv_inv] using transportWeight_inv G b r g⁻¹ a

/-- The entire base-field action identifies both whole eigenspaces. -/
theorem weightPermutation_space (g : affine (A := k) k ⟶ G) (a : derivedWeights G b r) :
    (characterSpace (closureObject G) b ρ a.val).map (fieldAction G b r g).toLinearMap =
      characterSpace (closureObject G) b ρ (weightPermutation G b r g a).val := by
  apply le_antisymm
  · rintro w ⟨v,hv,rfl⟩
    exact transportWeight_mem G b r g a v hv
  · intro w hw
    let v := fieldAction G b r g⁻¹ w
    have hv : v ∈ characterSpace (closureObject G) b ρ a.val := by
      have h := transportWeight_mem G b r g⁻¹ (transportWeight G b r g a) w hw
      rw [transportWeight_inv] at h
      exact h
    have he : fieldAction G b r g v = w := by
      change (fieldOperators G b r g * fieldOperators G b r g⁻¹) w = w
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    exact ⟨v,hv,he⟩
end LocalDensityMass.CommutatorWords
