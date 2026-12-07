import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingPrimitiveEquivalence
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingPrimitiveRecovery

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

local instance equivalenceHopf : HopfAlgebra κ
    (centralElementaryGamma G) := centralElementaryHopf G
local instance equivalenceAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
private def equivalenceEnvelopingHopf : HopfAlgebra κ
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)) :=
  FrobeniusEnvelopingHopf.hopf κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
    (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))

/-- Same constructed P(v_E) is a linear equivalence, respecting F.
This does not claim evaluation injectivity on nonprimitive elements. -/
theorem centralEnveloping_primitive_equivalence :
    ∃ e : @PrimitiveFrobeniusCoordinates.Carrier κ
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))
          inferInstance inferInstance (equivalenceEnvelopingHopf G)
          ≃ₗ[κ] centralPrimitives G,
      (∀ x, (e x : centralElementaryGamma G) =
        centralEnvelopingEvaluation G x) ∧
      (∀ r, (e.symm r : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
          (centralElementaryGamma G)) =
        FrobeniusEnvelopingAlgebra.generator κ _ (centralPrimitiveFrobenius G) r) ∧
      (∀ x, e (@PrimitiveFrobeniusCoordinates.frobenius κ
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))
          inferInstance inferInstance (equivalenceEnvelopingHopf G) inferInstance x) =
        centralPrimitiveFrobenius G (e x)) := by
  refine ⟨PrimitiveEnvelopingPrimitiveEquivalence.primitiveEquiv κ (centralElementaryGamma G),?_,?_,?_⟩
  · exact PrimitiveEnvelopingPrimitiveEquivalence.primitiveEquiv_apply κ (centralElementaryGamma G)
  · exact PrimitiveEnvelopingPrimitiveEquivalence.primitiveEquiv_symm_apply κ (centralElementaryGamma G)
  · exact PrimitiveEnvelopingPrimitiveEquivalence.primitiveEquiv_frobenius κ (centralElementaryGamma G)

/-- Every primitive of the same U(P(E)) killed by the same evaluation is zero.
The whole-algebra kernel is not asserted trivial. -/
theorem centralEnveloping_primitive_kernel_zero
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))
    (hx : FrobeniusEnvelopingGroup.delta κ (centralPrimitives G)
      (centralPrimitiveFrobenius G) x = 1 ⊗ₜ[κ] x + x ⊗ₜ[κ] 1)
    (he : centralEnvelopingEvaluation G x = 0) : x = 0 :=
  PrimitiveEnvelopingPrimitiveEquivalence.primitive_eq_zero_of_evaluation κ (centralElementaryGamma G) x hx he

/-- The precise coordinate left-exactness comparison in Milne14.44. Quotient
B,j,injection and both whole coalgebra/unit triangles are explicit hypotheses;
no construction or triviality of a cokernel is smuggled into this theorem. -/
theorem centralEnveloping_cokernel_primitives_zero
    (B : Type u) [CommRing B] [HopfAlgebra κ B]
    (j : B →ₐ[κ] PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G))
    (hj : Function.Injective j)
    (hδ : (FrobeniusEnvelopingGroup.delta κ (centralPrimitives G)
        (centralPrimitiveFrobenius G)).comp j =
      (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom κ B))
    (hε : (PrimitiveEnvelopingEvaluation.evaluation κ
        (centralElementaryGamma G)).comp j =
      (Algebra.ofId κ (centralElementaryGamma G)).comp (Bialgebra.counitAlgHom κ B)) :
    ∀ b : PrimitiveFrobeniusCoordinates.Carrier κ B, b = 0 :=
  PrimitiveEnvelopingPrimitiveEquivalence.primitives_zero_of_injective κ (centralElementaryGamma G) B j hδ hε hj

end LocalDensityMass.AffineCenter
