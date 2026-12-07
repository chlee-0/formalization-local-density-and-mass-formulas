import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingInvariantKernel
import LocalDensityMass.Geometry.Kernel.Quotients.RightInvariantAffineKernel
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingInvariantInjection
import LocalDensityMass.Foundations.FlagVarieties.AffineCenterElementaryCokernelFlags

/-! Whole evaluation injection through its invariant quotient.
The descending word-filtration argument supplies the kernel-control comparison;
triviality of a categorical cokernel is not treated as an exactness theorem. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
local instance injectionHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance injectionAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance injectionAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
/-- The constructed map has precisely the same whole evaluation coordinates. -/
theorem centralEnvelopingMap_coordinates :
    NaiveOrthogonal.affineOverHomEquiv
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))
      (centralElementaryObject G)
      (centralEnvelopingMap G) =
        centralEnvelopingEvaluation G := by
  letI original := centralElementaryGroup G
  exact PrimitiveEnvelopingInvariantInjection.coordinates (k := κ)
    (centralElementaryObject G)

include hG in
/-- Same constructed entire evaluation is injective. Its invariant
algebra is scalar by the Q theorem; kernel-preserving descending slices
produce an invariant from any hypothetical nonzero kernel element. -/
theorem centralEnvelopingEvaluation_injective :
    Function.Injective (centralEnvelopingEvaluation G) := by
  letI original := centralElementaryGroup G
  exact PrimitiveEnvelopingInvariantInjection.injective (k := κ)
    (centralElementaryObject G)
    (centralEnvelopingCokernel_scalar_surjective G hG)

/-- The same canonical evaluation, now with its inverse. -/
def centralEnvelopingEvaluationEquiv :
    PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)
      ≃ₐ[κ] centralElementaryGamma G :=
  AlgEquiv.ofBijective (centralEnvelopingEvaluation G)
    ⟨centralEnvelopingEvaluation_injective G hG,
      centralEnvelopingEvaluation_surjective G hG⟩

include hG in
theorem centralEnvelopingEvaluation_left_inverse
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G)) :
    (centralEnvelopingEvaluationEquiv G hG).symm
      (centralEnvelopingEvaluation G x) = x :=
  (centralEnvelopingEvaluationEquiv G hG).symm_apply_apply x

include hG in
theorem centralEnvelopingEvaluation_right_inverse
    (x : centralElementaryGamma G) :
    centralEnvelopingEvaluation G
      ((centralEnvelopingEvaluationEquiv G hG).symm x) = x :=
  (centralEnvelopingEvaluationEquiv G hG).apply_symm_apply x

/-- The constructed v_E is the hom of this base-field scheme iso. -/
def centralEnvelopingIso :
    centralElementaryObject G ≅
      AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (centralElementaryGamma G)) :=
  (ComponentAffine.globalIso (centralElementaryObject G)).trans
    (ComponentAffine.algebraIso (centralEnvelopingEvaluationEquiv G hG))

include hG in
theorem centralEnvelopingIso_hom :
    (centralEnvelopingIso G hG).hom =
      centralEnvelopingMap G := rfl

include hG in
/-- The constructed inverse is also a group morphism, with the and enveloping group structures. No group-equivalence certificate. -/
theorem centralEnvelopingIso_inverse_group :
    letI original := centralElementaryGroup G
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
      FrobeniusEnvelopingGroup.group κ (centralPrimitives G)
        (centralPrimitiveFrobenius G)
    IsMonHom (centralEnvelopingIso G hG).inv := by
  letI original := centralElementaryGroup G
  letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
    FrobeniusEnvelopingGroup.group κ (centralPrimitives G)
      (centralPrimitiveFrobenius G)
  letI : IsMonHom (centralEnvelopingIso G hG).hom := by
    rw [centralEnvelopingIso_hom]
    exact (centralEnvelopingMap_group_closed G hG).1
  exact CategoryTheory.instIsMonHomInvOfHom _

end LocalDensityMass.AffineCenter
