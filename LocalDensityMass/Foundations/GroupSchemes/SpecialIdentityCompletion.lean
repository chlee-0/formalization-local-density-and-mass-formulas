import LocalDensityMass.Foundations.GroupSchemes.IdentityCompletion
import LocalDensityMass.Foundations.GroupSchemes.SpecialIdentityTransfer

/-! Counit-kernel completion of the same special ambient identity ring.
The source embeds by noetherian local separation, not an assumed domain.
Completion domainhood remains explicit in the conditional reflection comparison. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B F : Type u} [CommRing A] [IsLocalRing A] [IsDomain A] [CommRing B]
  [Algebra A B] [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The augmentation ideal of the special local ring. It is distinct
from the preimage of the DVR maximal ideal used to construct that local ring. -/
def specialIdentityCompletionIdeal : Ideal (SpecialAmbientIdentity G a c ε hε) :=
  IdentityCompletion.pointIdeal (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))

abbrev SpecialAmbientCompletion :=
  IdentityCompletion.Ring (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))

/-- The canonical special source coefficients in its point completion. -/
def specialCompletionCoefficient : SpecialAmbientIdentity G a c ε hε →ₐ[A]
    SpecialAmbientCompletion G a c ε hε :=
  IdentityCompletion.coefficient (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))

/-- The integral counit on the same completed special ambient ring. -/
def specialCompletionCounit : SpecialAmbientCompletion G a c ε hε →ₐ[A] A :=
  IdentityCompletion.counit (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))

omit [IsDomain A] in
/-- Entire completed point square, preserving all special-local source values. -/
theorem specialCompletion_point :
    (specialCompletionCounit G a c ε hε).comp (specialCompletionCoefficient G a c ε hε) =
      SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) :=
  IdentityCompletion.point_square _

omit [IsDomain A] in
/-- Noetherian special-local data give point-adic separation. -/
theorem specialCompletion_hausdorff :
    IsHausdorff (specialIdentityCompletionIdeal G a c ε hε)
      (SpecialAmbientIdentity G a c ε hε) := by
  letI := specialAmbientIdentity_noetherian G a c ε hε
  exact IdentityCompletion.hausdorff _

omit [IsDomain A] in
/-- The source embeds in its same completion, with no domain hypothesis. -/
theorem specialCompletionCoefficient_injective :
    Function.Injective (specialCompletionCoefficient G a c ε hε) := by
  letI := specialAmbientIdentity_noetherian G a c ε hε
  exact IdentityCompletion.coefficient_injective _

omit [IsDomain A] in
/-- Every integral ambient coefficient retains its literal integral counit value. -/
theorem specialCompletion_integral_point (r : Ambient G a c) :
    specialCompletionCounit G a c ε hε (specialCompletionCoefficient G a c ε hε
      (algebraMap _ _ r)) = specialAmbientCounit G a c ε hε r := by
  have hp := DFunLike.congr_fun (specialCompletion_point G a c ε hε)
    (algebraMap (Ambient G a c) (SpecialAmbientIdentity G a c ε hε) r)
  exact hp.trans (SpecialIdentity.localCounit_algebraMap _ r)

omit [IsDomain A] in
/-- Ambient formal smoothness gives adic lifts for every target
and ideal, retaining the entire prescribed first-coordinate map over base A. -/
theorem specialCompletion_exists_lift
    {S : Type u} [CommRing S] [Algebra A S] (I : Ideal S)
    (f : SpecialAmbientIdentity G a c ε hε →ₐ[A] S ⧸ I) :
    ∃ g : SpecialAmbientIdentity G a c ε hε →ₐ[A] AdicCompletion I S,
      ((AdicCompletion.evalOneₐ I).restrictScalars A).comp g = f := by
  letI := specialAmbientIdentity_formallySmooth G a c ε hε
  exact IdentityCompletion.exists_lift I f

omit [IsDomain A] in
/-- Exact completion-domain hypothesis would prove the special
local domain. Neither domain is assumed by the source completion constructor. -/
theorem specialAmbientIdentity_domain_of_completion
    [IsDomain (SpecialAmbientCompletion G a c ε hε)] :
    IsDomain (SpecialAmbientIdentity G a c ε hε) :=
  (specialCompletionCoefficient_injective G a c ε hε).isDomain
    (specialCompletionCoefficient G a c ε hε)

variable (F) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The generic square reflects conditionally from domainhood of this
exact point completion. Its source domainhood is still open. -/
theorem specialLocalComparison_bijective_of_completion_domain
    [IsDomain (SpecialAmbientCompletion G a c ε hε)]
    (hg : GenericLocalKernelConclusion G a c F ε hε) :
    Function.Bijective (specialLocalComparison G a c ε hε) := by
  letI := specialAmbientIdentity_domain_of_completion G a c ε hε
  exact specialLocalComparison_bijective_of_domain F G a c ε hε hg

/-- The same separated completion and point, with no domain field. -/
def SpecialCompletionConclusion : Prop :=
  IsHausdorff (specialIdentityCompletionIdeal G a c ε hε)
    (SpecialAmbientIdentity G a c ε hε) ∧
  Function.Injective (specialCompletionCoefficient G a c ε hε) ∧
  (specialCompletionCounit G a c ε hε).comp (specialCompletionCoefficient G a c ε hε) =
    SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε)

omit [IsDomain A] in
theorem specialCompletionConclusion : SpecialCompletionConclusion G a c ε hε :=
  ⟨specialCompletion_hausdorff G a c ε hε,
    specialCompletionCoefficient_injective G a c ε hε, specialCompletion_point G a c ε hε⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source derives separated special identity completions and counits at same witnesses. -/
theorem geometricDilatationStage_specialIdentityCompletion
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hz : L.geometricDilatationStage_identityDefect D m = 0) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        ∃ hr : r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
            (SmoothCenterPresentation.finiteGenerators A B.carrier).1,
          Center.ZeroDefectComparisonNeighborhood G a c κ F D.reduction_surjective
            D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero hε
            D.uniformizer_irreducible
            (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm) hr ∧
          GenericIdentityConclusion G a c F (counit (A := A) B.carrier) hε ∧
          Algebra.Smooth F (B.carrier ⊗[A] F) ∧
          GenericLocalKernelConclusion G a c F (counit (A := A) B.carrier) hε ∧
          SpecialIdentityConclusion G a c F (counit (A := A) B.carrier) hε ∧
          SpecialCompletionConclusion G a c (counit (A := A) B.carrier) hε := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial⟩ :=
    L.geometricDilatationStage_specialIdentityComparison D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial,
    specialCompletionConclusion _ _ _ _ hε⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialIdentityCompletion_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialIdentityCompletion D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
