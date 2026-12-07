import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraDualNumbers
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelSkewPrimitive

/-! For every finite subcoalgebra embedded in same constructed Q, its
convolution dual has no surjective algebra map to dual numbers.
The theorem does not assume such a quotient or a coetale certificate. -/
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
/-- Same constructed Q rules out every dual-number quotient of every finite coalgebra dual. -/
theorem centralEnvelopingCokernel_no_dual_number_quotient :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (C : Type u) [AddCommGroup C] [Module κ C] [Coalgebra κ C] [Module.Finite κ C]
      (j : C →ₗc[κ] centralEnvelopingCokernelAlgebra G),
      Function.Injective j →
      ∀ f : FiniteCoalgebraDualNumbers.DualAlgebra (k := κ) C →ₐ[κ] TrivSqZeroExt κ κ,
        ¬ Function.Surjective f := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro C _ _ _ _ j hj f
  apply FiniteCoalgebraDualNumbers.not_surjective_of_skew_zero C f j hj
  exact centralEnvelopingCokernel_skew_primitives_zero G hG

end LocalDensityMass.AffineCenter
