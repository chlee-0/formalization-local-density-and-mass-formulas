import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingConilpotence
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation
import LocalDensityMass.Geometry.Components.RationalDescent.AffineCenterElementaryFrobenius

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

local instance conilpotentHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance conilpotentAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra

/-- Same constructed U(P(E)) has finite tensor-stable cuts and mixed nilpotence.
No finite k-dimension,F-stable closure,filtration or unipotence certificate is supplied. -/
theorem centralEnveloping_finite_cut_nilpotent :
    ∃ I : Type u, ∃ b : Module.Basis I κ (centralPrimitives G),
    ∀ x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G),
    ∃ s : Finset I,
      x ∈ FrobeniusEnvelopingConilpotence.cut (centralPrimitiveFrobenius G) b s ∧
      Module.Finite κ (FrobeniusEnvelopingConilpotence.cut (centralPrimitiveFrobenius G) b s) ∧
      (∀ y ∈ FrobeniusEnvelopingConilpotence.cut (centralPrimitiveFrobenius G) b s,
        FrobeniusEnvelopingGroup.delta κ (centralPrimitives G)
          (centralPrimitiveFrobenius G) y ∈
          LinearMap.range (TensorProduct.map
            (FrobeniusEnvelopingConilpotence.cut (centralPrimitiveFrobenius G) b s).subtype
            (FrobeniusEnvelopingConilpotence.cut (centralPrimitiveFrobenius G) b s).subtype)) ∧
      (∀ ps : List (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
          (centralElementaryGamma G) →ₗ[κ] κ), s.card < ps.length →
        (∀ φ ∈ ps, φ 1 = 0) → ∀ y ∈ FrobeniusEnvelopingConilpotence.cut
          (centralPrimitiveFrobenius G) b s,
          FrobeniusEnvelopingConilpotence.mixedSlice (centralPrimitiveFrobenius G) ps y = 0) := by
  let b := Module.Free.chooseBasis κ (centralPrimitives G)
  exact ⟨_,b,fun x => FrobeniusEnvelopingConilpotence.finite_cut_nilpotent
    (centralPrimitiveFrobenius G) b (PrimitiveFrobeniusCoordinates.frobenius_smul κ _) x⟩

/-- ONE bound kills all sufficiently long mixed augmentation slices of the same element. -/
theorem centralEnveloping_mixed_slices_nilpotent
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)) :
    ∃ n : ℕ, ∀ ps : List (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (centralElementaryGamma G) →ₗ[κ] κ), n < ps.length →
      (∀ φ ∈ ps, φ 1 = 0) →
      FrobeniusEnvelopingConilpotence.mixedSlice (centralPrimitiveFrobenius G) ps x = 0 := by
  exact FrobeniusEnvelopingConilpotence.exists_mixed_bound
    (centralPrimitiveFrobenius G)
    (Module.Free.chooseBasis κ (centralPrimitives G))
    (PrimitiveFrobeniusCoordinates.frobenius_smul κ _) x
end LocalDensityMass.AffineCenter
