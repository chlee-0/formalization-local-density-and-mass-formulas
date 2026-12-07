import LocalDensityMass.Foundations.HopfAlgebras.AffineGroupLikeSpanning
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraGroupLike
import LocalDensityMass.Foundations.FiniteGroups.FiniteArtinianSplitDual
import LocalDensityMass.Foundations.FiniteGroups.FiniteArtinianLocalFactors
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelExtendedCuts
import LocalDensityMass.Foundations.FlatDescent.TensorFiniteCoefficientFamily
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraScalarCuts
import LocalDensityMass.Foundations.HopfAlgebras.AffineCocommutativeCoalgebra
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelPrimitiveBaseChange
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelDualNumbers

/-! Every scalar finite coefficient family supplies finite coalgebra embedding and its finite Artinian commutative convolution dual. -/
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
/-- The same constructed scalar coordinate coalgebra is spanned by its group-like elements,constructed inside finite cuts for each element. -/
theorem centralEnvelopingCokernel_groupLike_span :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (centralEnvelopingCokernelAlgebra G)) :=
      centralEnvelopingCokernelGroup G hG
    letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K],
      Submodule.span K {x : K ⊗[κ] centralEnvelopingCokernelAlgebra G |
        IsGroupLikeElem K x} = ⊤ := by
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI native : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) :=
    AffineHopf.hopf (k := κ) _
  letI : Module κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ (centralEnvelopingCokernelAlgebra G) :=
    native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro K _ _ _
  let R : Type u := centralEnvelopingCokernelAlgebra G
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) R) := target
  letI : Module κ R := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra κ R := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  apply AffineGroupLikeSpanning.span (k := κ) R K
    (centralEnvelopingCokernel_point_comm G hG)
  intro C _ _ _ _ j hj f
  exact centralEnvelopingCokernel_field_no_dual_number_quotient G hG K C j hj f

end LocalDensityMass.AffineCenter
