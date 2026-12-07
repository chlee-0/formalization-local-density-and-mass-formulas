import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingPrimitiveRecovery
import LocalDensityMass.Lattice.AffineCenterElementaryEnvelopingBasis

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

local instance recoveryHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance recoveryAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra

/-- Every primitive of same U(P(E)) is ONE UNIQUE primitive generator. The whole coproduct,including tensor infinitesimals,
is used. No primitive-recovery,FG,evaluation-injectivity or classification premise. -/
theorem centralEnveloping_primitive_recovery
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G))
    (hx : FrobeniusEnvelopingGroup.delta κ (centralPrimitives G)
      (centralPrimitiveFrobenius G) x = 1 ⊗ₜ[κ] x + x ⊗ₜ[κ] 1) :
    ∃! r : centralPrimitives G,
      FrobeniusEnvelopingAlgebra.generator κ _
        (centralPrimitiveFrobenius G) r = x := by
  obtain ⟨r,hr⟩ := FrobeniusEnvelopingPrimitiveRecovery.exists_generator_of_primitive
    (centralPrimitiveFrobenius G)
    (PrimitiveFrobeniusCoordinates.frobenius_smul κ _) x hx
  refine ⟨r,hr,?_⟩
  intro s hs
  exact (centralEnveloping_generator_injective G) (hs.trans hr.symm)

end LocalDensityMass.AffineCenter
