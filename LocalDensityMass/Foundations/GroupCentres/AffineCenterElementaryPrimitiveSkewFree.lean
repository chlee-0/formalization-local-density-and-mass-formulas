import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewTorsionFree
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryPrimitiveFiniteGeneration
import Mathlib.RingTheory.Finiteness.Cardinality

/-! Primitive module freeness derived from finite generation
and torsion-freeness. No freeness or basis certificate supplied. -/
noncomputable section
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)

include hG in
/-- Same constructed P(E) is free over skew κ[F]. -/
theorem centralPrimitiveSkewFree :
    letI := centralPrimitiveSkewModule G
    Module.Free (SkewPolynomial κ) (centralPrimitives G) := by
  letI := centralPrimitiveSkewModule G
  letI := centralPrimitiveSkewFinite G hG
  letI := centralPrimitiveSkewTorsionFree G
  exact FrobeniusSkewTorsionFree.free

include hG in
/-- Finite index and finite skew basis;zero rank retained. -/
theorem centralPrimitiveSkew_exists_basis :
    letI := centralPrimitiveSkewModule G
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) (SkewPolynomial κ)
      (centralPrimitives G)) := by
  letI := centralPrimitiveSkewModule G
  letI := centralPrimitiveSkewFinite G hG
  letI := centralPrimitiveSkewFree G hG
  let b := Module.Free.chooseBasis (SkewPolynomial κ) (centralPrimitives G)
  letI : Finite (Module.Free.ChooseBasisIndex (SkewPolynomial κ)
    (centralPrimitives G)) := Module.Finite.finite_basis b
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex (SkewPolynomial κ)
    (centralPrimitives G))
  exact ⟨_,⟨b.reindex (Fintype.equivFin _)⟩⟩

end LocalDensityMass.AffineCenter
