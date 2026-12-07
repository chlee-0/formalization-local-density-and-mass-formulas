import LocalDensityMass.Foundations.Representations.CharacterCoactionEigenspaces
import LocalDensityMass.Foundations.Representations.CommutativeRepresentationLine

/-! Whole character eigenspaces of ANY affine group action.
The finite weight set is derived. No commutative/diagonalizable premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module Coalgebra
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)
local instance weightCoordinateGroup : GrpObj (affine (A := k) (coordinateRing E)) :=
  AffineFieldFlat.coordinateGroup E

/-- Coordinate coalgebra derived from the group. -/
def representationCoordinateCoalgebra : Coalgebra k (coordinateRing E) :=
  AffineFiniteCoalgebra.ambient (k := k) (coordinateRing E)
local instance weightCoordinateCoalgebra : Coalgebra k (coordinateRing E) :=
  representationCoordinateCoalgebra E

/-- Characters are whole group-like coordinate elements. -/
abbrev CoordinateCharacter := GroupLike k (coordinateRing E)

/-- Both character equations in the coordinate algebra. -/
theorem coordinateCharacter_laws (a : CoordinateCharacter E) :
    comultiplication (A := k) (coordinateRing E) a.val = a.val ⊗ₜ[k] a.val ∧
      counit (A := k) (coordinateRing E) a.val = 1 :=
  ⟨a.isGroupLikeElem_val.comul_eq_tmul_self,a.isGroupLikeElem_val.counit_eq_one⟩

/-- Entire coaction eigenspace for the character. -/
def characterSpace (a : CoordinateCharacter E) : Submodule k V :=
  CharacterCoaction.space (coaction E b r) a

theorem mem_characterSpace (a : CoordinateCharacter E) (v : V) :
    v ∈ characterSpace E b r a ↔ coaction E b r v = v ⊗ₜ[k] a.val :=
  CharacterCoaction.mem_space _ a v

/-- All whole character eigenspaces have direct sum. -/
theorem characterSpaces_independent : iSupIndep (characterSpace E b r) :=
  CharacterCoaction.spaces_independent _

/-- Type of the nonzero character eigenspaces of this action. -/
abbrev occurringCharacters := CharacterCoaction.Weight (coaction E b r)

/-- Genuine finite coordinates derive finite nonzero character support. -/
theorem occurringCharacters_finite : Finite (occurringCharacters E b r) := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  exact CharacterCoaction.finite_weights _

/-- Every scalar algebra retains the character equation,including
zero/nonreduced receivers and all vectors in the whole eigenspace. -/
theorem characterSpace_all_scalar (a : CoordinateCharacter E) (v : V)
    (hv : v ∈ characterSpace E b r a)
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ E) (c : T) :
    operators E b r T p (c ⊗ₜ[k] v) =
      (c * coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a.val) ⊗ₜ[k] v :=
  pure_coaction_evaluate E b r v a.val ((mem_characterSpace E b r a v).mp hv) T p c

/-- The scalar of every character is a unit on every test algebra. -/
theorem coordinateCharacter_unit (a : CoordinateCharacter E)
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ E) :
    IsUnit (coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a.val) :=
  coordinatePointCharacter_isUnit E a.val (coordinateCharacter_laws E a).1
    (coordinateCharacter_laws E a).2 T p

/-- Every scalar equation is equivalent to membership in the whole eigenspace.
The converse uses the universal point, not reduced point detection. -/
theorem mem_characterSpace_iff_all_scalar (a : CoordinateCharacter E) (v : V) :
    v ∈ characterSpace E b r a ↔
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (p : affine (A := k) T ⟶ E) (c : T),
      operators E b r T p (c ⊗ₜ[k] v) =
        (c * coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom) a.val) ⊗ₜ[k] v := by
  constructor
  · exact fun hv T _ _ p c => characterSpace_all_scalar E b r a v hv T p c
  · intro h
    rw [mem_characterSpace]
    have he := h (coordinateRing E) (universalPoint E) 1
    have hid : coordinates (coordinateRing E)
        (universalPoint E ≫ (ComponentAffine.globalIso E).hom) =
          AlgHom.id k (coordinateRing E) := by
      rw [universalPoint,Iso.inv_hom_id]
      exact AffineGroupCoalgebra.coordinates_id _
    rw [hid,AlgHom.id_apply,one_mul] at he
    change (TensorProduct.comm k (coordinateRing E) V)
      (operators E b r (coordinateRing E) (universalPoint E) (1 ⊗ₜ[k] v)) = _
    rw [he,TensorProduct.comm_tmul]
end LocalDensityMass.SchemeLinear
