import LocalDensityMass.Foundations.HopfAlgebras.AffineSkewPrimitiveNormalization
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingCokernel

/-! Exact group-like division obstruction in12.18 for the constructed Q.
The primitive-zero input is derived from the existing theorem. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)

include hG in
/-- Every normalized skew primitive in same affine group Q is zero.
No primitive-free,FT,quotient,multiplicative-type or triviality certificate. -/
theorem centralEnvelopingCokernel_skew_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    ∀ a b : centralEnvelopingCokernelAlgebra G,
      AffineEtaleReduction.comultiplication (A := κ) _ a = a ⊗ₜ[κ] a →
      AffineEtaleReduction.counit (A := κ) _ a = 1 →
      AffineEtaleReduction.comultiplication (A := κ) _ b = a ⊗ₜ[κ] b + b ⊗ₜ[κ] a →
      b = 0 := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  intro a b ha hε hb
  apply AffineSkewPrimitiveNormalization.skew_eq_zero _ a ha hε _ b hb
  intro r hr
  have hz := centralEnvelopingCokernel_primitives_zero G hG ⟨r,hr⟩
  exact congrArg Subtype.val hz

end LocalDensityMass.AffineCenter
