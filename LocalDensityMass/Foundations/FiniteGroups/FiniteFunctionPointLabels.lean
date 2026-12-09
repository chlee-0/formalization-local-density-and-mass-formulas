import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionPointLabelsCore
import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionGroupActors

/-! Every field-valued point of the retained finite-function group is evaluation
at one unique group label. No algebraic closedness or point certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFunctionGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {E C : Type u} [Field E] [Fintype C] [DecidableEq C]

variable [Group C]
local instance labelledFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := E) (C → E)) :=
  schemeGroup

/-- Every retained actor acts on field points through the same group label. -/
theorem evaluationPoint_actor (a : MulAut C) (c : C) :
    actorPoints a (𝟙_ _) (evaluationPoint (E := E) c) = evaluationPoint (a c) := by
  apply SemilinearPointFamily.points_ext
  intro f
  have h := ComponentAffine.fieldPointCoordinates_postcompose (evaluationPoint (E := E) c)
    (actorAlgebra (k := E) a).toAlgHom
  change ComponentAffine.fieldPointCoordinates (evaluationPoint c ≫
    AffineEtaleReduction.affineMap (actorAlgebra (k := E) a).toAlgHom) f = _
  rw [h, evaluationPoint_coordinates, evaluationPoint_coordinates]
  rfl

end LocalDensityMass.FiniteFunctionGroup

namespace LocalDensityMass.RepresentationFixedPoints
universe u
variable {H G P : Type u} [Group H] [Group G] [Group P]

/-- Fixed subgroup of an ordinary group representation. -/
def fixedSubgroup (ρ : H →* MulAut G) : Subgroup G where
  carrier := {g | ∀ σ, ρ σ g = g}
  one_mem' := fun σ => (ρ σ).map_one
  mul_mem' := fun ha hb σ => by rw [(ρ σ).map_mul, ha σ, hb σ]
  inv_mem' := fun ha σ => by rw [(ρ σ).map_inv, ha σ]

/-- An equivariant group equivalence restricts to the fixed subgroups. -/
def fixedEquiv (ρ : H →* MulAut G) (τ : H →* MulAut P) (e : G ≃* P)
    (h : ∀ σ g, τ σ (e g) = e (ρ σ g)) : fixedSubgroup ρ ≃* fixedSubgroup τ where
  toFun g := ⟨e g.val, fun σ => by rw [h, g.property σ]⟩
  invFun p := ⟨e.symm p.val, fun σ => by
    apply e.injective
    rw [← h, MulEquiv.apply_symm_apply, p.property σ]⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g.val)
  right_inv p := Subtype.ext (e.apply_symm_apply p.val)
  map_mul' g t := Subtype.ext (e.map_mul g.val t.val)

end LocalDensityMass.RepresentationFixedPoints
