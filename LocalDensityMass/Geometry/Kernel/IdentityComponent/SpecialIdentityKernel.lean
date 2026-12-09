import LocalDensityMass.Foundations.CommutativeAlgebra.PolynomialCompletionDomain
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.SpecialCompletedCoordinates

/-! Special-identity kernel elimination, without a domain certificate.
The proved parameter-completion domain reflects through the same true
coordinate equivalence and separated embedding. Smoothness here is formal
smoothness of the special localized source over A, not global Smooth. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [IsDomain A]
  [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The same parameter completion is a domain. Only base domainhood is required. -/
instance specialParameterCompletion_domain : IsDomain (SpecialParameterCompletion G a c) :=
  PolynomialCompletionDomain.isDomain

/-- The exact special ambient domain is derived from coordinates and separation. -/
theorem specialAmbientIdentity_domain : IsDomain (SpecialAmbientIdentity G a c ε hε) :=
  specialAmbientIdentity_domain_of_parameter_completion G a c ε hε

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The special-to-generic map injects without an extra domain hypothesis. -/
theorem specialAmbientToGeneric_injective : Function.Injective (specialAmbientToGeneric G a c F ε hε) := by
  letI := specialAmbientIdentity_domain G a c ε hε
  exact SpecialIdentity.toGeneric_injective_of_domain F (specialAmbientCounit G a c ε hε)

variable (hg : GenericLocalKernelConclusion G a c F ε hε)
include hg

/-- Generic kernel vanishing now reflects to the entire special comparison. -/
theorem specialLocalComparison_bijective : Function.Bijective (specialLocalComparison G a c ε hε) :=
  specialLocalComparison_bijective_of_parameter_completion_domain G a c ε hε F hg

/-- No special comparison kernel element remains. -/
theorem specialLocalComparison_ker : RingHom.ker (specialLocalComparison G a c ε hε).toRingHom = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp (specialLocalComparison_bijective G a c ε hε F hg).injective

/-- The A-local equivalence retains the entire comparison. -/
def specialLocalEquiv : SpecialAmbientIdentity G a c ε hε ≃ₐ[A] SpecialFiberIdentityLocalRing G a c ε hε :=
  AlgEquiv.ofBijective (specialLocalComparison G a c ε hε)
    (specialLocalComparison_bijective G a c ε hε F hg)

@[simp] theorem specialLocalEquiv_apply (z : SpecialAmbientIdentity G a c ε hε) :
    specialLocalEquiv G a c ε hε F hg z = specialLocalComparison G a c ε hε z := rfl

/-- All coefficients agree with the same algebra comparison. -/
theorem specialLocalEquiv_coefficient (z : Ambient G a c) :
    specialLocalEquiv G a c ε hε F hg (algebraMap _ _ z) =
      algebraMap _ _ (comparison G a c z) :=
  SpecialIdentity.comparison_algebraMap _ _ _ rfl z

/-- The inverse retains all comparison images. -/
theorem specialLocalEquiv_symm_image (z : SpecialAmbientIdentity G a c ε hε) :
    (specialLocalEquiv G a c ε hε F hg).symm (specialLocalComparison G a c ε hε z) = z :=
  (specialLocalEquiv G a c ε hε F hg).symm_apply_apply z

/-- The entire integral counit square is preserved by the A-local equivalence. -/
theorem specialLocalEquiv_point :
    (SpecialIdentity.localCounit (localizedAugmentation G a c ε hε)).comp
      (specialLocalEquiv G a c ε hε F hg).toAlgHom =
      SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) :=
  specialLocalComparison_point G a c ε hε

/-- Base-formal smoothness transports to the special localized source. -/
theorem specialFiberIdentityLocalRing_formallySmooth : Algebra.FormallySmooth A (SpecialFiberIdentityLocalRing G a c ε hε) := by
  letI := specialAmbientIdentity_formallySmooth G a c ε hε
  exact Algebra.FormallySmooth.of_equiv (specialLocalEquiv G a c ε hε F hg)

/-- Base-A H1 vanishes for this exact localized source, not a residue-center algebra. -/
theorem specialIdentity_h1 : Subsingleton (Algebra.H1Cotangent A (SpecialFiberIdentityLocalRing G a c ε hε)) := by
  letI := specialFiberIdentityLocalRing_formallySmooth G a c ε hε F hg
  infer_instance

/-- All special conclusions are derived at same witnesses. No domain or H1 certificate. -/
def SpecialLocalKernelConclusion : Prop :=
  IsDomain (SpecialParameterCompletion G a c) ∧
  IsDomain (SpecialAmbientIdentity G a c ε hε) ∧
  Function.Injective (specialAmbientToGeneric G a c F ε hε) ∧
  RingHom.ker (specialLocalComparison G a c ε hε).toRingHom = ⊥ ∧
  Function.Bijective (specialLocalComparison G a c ε hε) ∧
  Algebra.FormallySmooth A (SpecialFiberIdentityLocalRing G a c ε hε) ∧
  Subsingleton (Algebra.H1Cotangent A (SpecialFiberIdentityLocalRing G a c ε hε))

theorem specialLocalKernelConclusion : SpecialLocalKernelConclusion G a c ε hε F :=
  ⟨specialParameterCompletion_domain G a c, specialAmbientIdentity_domain G a c ε hε,
    specialAmbientToGeneric_injective G a c ε hε F, specialLocalComparison_ker G a c ε hε F hg,
    specialLocalComparison_bijective G a c ε hε F hg, specialFiberIdentityLocalRing_formallySmooth G a c ε hε F hg,
    specialIdentity_h1 G a c ε hε F hg⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs special domain/kernel-zero/local A-formal smoothness at same witnesses. -/
theorem geometricDilatationStage_specialIdentityKernel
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
          SpecialCompletionConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialCoordinateConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialParameterCompletionConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialSecondOrderConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialLiftedAdicConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialCompletedCoordinateConclusion G a c (counit (A := A) B.carrier) hε ∧
          SpecialLocalKernelConclusion G a c (counit (A := A) B.carrier) hε F := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted, hcompleted⟩ :=
    L.geometricDilatationStage_specialCompletedCoordinates D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted,
    hcompleted, specialLocalKernelConclusion _ _ _ _ hε F hkernel⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialIdentityKernel_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialIdentityKernel D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
