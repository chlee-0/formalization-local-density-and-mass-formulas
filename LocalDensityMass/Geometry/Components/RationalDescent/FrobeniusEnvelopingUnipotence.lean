import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingFixedVectors
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingUnipotence
open FrobeniusEnvelopingAlgebra AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k M : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M)
local instance : GrpObj (affine (A := k) (Coordinate k M F)) := FrobeniusEnvelopingGroup.group k M F
local instance unipotentAffine : IsAffine (affine (A := k) (Coordinate k M F)).left :=
  inferInstanceAs (IsAffine (Spec _))

theorem extracted_delta : comultiplication (A := k) (Coordinate k M F) =
    FrobeniusEnvelopingGroup.delta k M F := by
  apply (coordinatesEquiv (Coordinate k M F)).symm.injective
  exact (ComponentAffine.extracted_comultiplication (B := Coordinate k M F)).symm.trans
    (FrobeniusEnvelopingGroup.group_multiplication_tensor k M F)

/-- Universal finite rational scheme unipotence, without skew FG or reducedness. -/
theorem unipotent (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m) :
    SchemeLinear.IsUnipotent (affine (A := k) (Coordinate k M F)) := by
  intro W _ _ _ _ N b r
  let ρ := SchemeLinear.nativeCoaction (Coordinate k M F) b r
  have hc : ∀ v, TensorProduct.map ρ LinearMap.id (ρ v) =
      (TensorProduct.assoc k W (Coordinate k M F) (Coordinate k M F)).symm
        (TensorProduct.map LinearMap.id (FrobeniusEnvelopingGroup.delta k M F).toLinearMap (ρ v)) := by
    intro v
    rw [← extracted_delta F]
    exact SchemeLinear.nativeCoaction_coassoc _ b r v
  obtain ⟨v,hv,he⟩ := FrobeniusEnvelopingFixedVectors.exists_invariant F ρ hc
    (Module.Free.chooseBasis k M) hF (counit (A := k) (Coordinate k M F)).toLinearMap
    (map_one (counit (A := k) (Coordinate k M F))) (SchemeLinear.nativeCoaction_counit _ b r)
  exact ⟨v,hv,(SchemeLinear.invariant_iff _ b r v).mp he⟩
end LocalDensityMass.FrobeniusEnvelopingUnipotence
