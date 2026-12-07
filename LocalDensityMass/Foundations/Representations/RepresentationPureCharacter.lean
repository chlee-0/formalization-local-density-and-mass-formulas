import LocalDensityMass.Foundations.Representations.RepresentationFieldAction

/-! Whole character coefficient DERIVED from a genuine nonzero pure coaction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)
local instance pureCoordinateGroup : GrpObj (affine (A := k) (coordinateRing G)) :=
  AffineFieldFlat.coordinateGroup G
local instance pureCoordinateCoalgebra : Coalgebra k (coordinateRing G) := representationCoordinateCoalgebra G

/-- Coassociativity/counit derive both whole group-like equations. -/
theorem pure_coaction_character_laws (v : V) (hv : v ≠ 0)
    (a : coordinateRing G) (ha : coaction G b r v = v ⊗ₜ[k] a) :
    comultiplication (A := k) (coordinateRing G) a = a ⊗ₜ[k] a ∧
      counit (A := k) (coordinateRing G) a = 1 := by
  have hco := nativeCoaction_coassoc (coordinateRing G) b (gammaPullbackRepresentation G b r)
  have hcu := nativeCoaction_counit (coordinateRing G) b (gammaPullbackRepresentation G b r)
  rw [gammaPullbackRepresentation_coaction] at hco hcu
  exact CocommutativeComodule.pure_coefficient
    (comultiplication (A := k) (coordinateRing G)).toLinearMap
    (coaction G b r) hco (counit (A := k) (coordinateRing G)).toLinearMap hcu v hv a ha

/-- Character, without a group-like certificate premise. -/
def characterOfPure (v : V) (hv : v ≠ 0)
    (a : coordinateRing G) (ha : coaction G b r v = v ⊗ₜ[k] a) : CoordinateCharacter G :=
  ⟨a,⟨(pure_coaction_character_laws G b r v hv a ha).2,
    (pure_coaction_character_laws G b r v hv a ha).1⟩⟩
end LocalDensityMass.SchemeLinear
