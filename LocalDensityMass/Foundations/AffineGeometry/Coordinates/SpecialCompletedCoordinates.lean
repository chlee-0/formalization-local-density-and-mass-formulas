import LocalDensityMass.Foundations.LocalFields.AdicCompletionCoordinateEquiv
import LocalDensityMass.Foundations.LocalFields.AdicQuotientAutomorphism
import LocalDensityMass.Foundations.LocalFields.SpecialLiftedAdic

/-! All-power coordinate equivalences and a corrected true completion inverse.
Domain and source H1/smoothness remain separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A]
variable {n s : ℕ} (G : Algebra.Generators A B (Fin n))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin n)
variable (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap G a (minorImage G a c))))

/-- The forward and chosen reverse quotients are both bijective at every power. -/
theorem specialParameterQuotients_bijective (m : ℕ) :
    Function.Bijective (specialParameterQuotientMap G a c ε hε m) ∧
      Function.Bijective (specialLiftedQuotientMap G a c ε hε m) := by
  apply AdicQuotientComparison.bijective (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε)
    (specialParameterQuotientMap G a c ε hε) (specialLiftedQuotientMap G a c ε hε)
    (fun h => specialParameterQuotientMap_factor G a c ε hε h)
    (fun h => specialLiftedQuotientMap_factor G a c ε hε h) ?_ ?_ m
  · apply AlgHom.ext
    intro x
    rw [AlgHom.comp_apply, specialLiftedQuotientMap_two]
    change specialParameterQuotientMap G a c ε hε 2 ((specialSecondOrderQuotientEquiv G a c ε hε).symm x) = x
    rw [← specialSecondOrderQuotientEquiv_apply G a c ε hε]
    exact (specialSecondOrderQuotientEquiv G a c ε hε).apply_symm_apply x
  · apply AlgHom.ext
    intro x
    rw [AlgHom.comp_apply, specialLiftedQuotientMap_two]
    change (specialSecondOrderQuotientEquiv G a c ε hε).symm (specialParameterQuotientMap G a c ε hε 2 x) = x
    rw [← specialSecondOrderQuotientEquiv_apply G a c ε hε]
    exact (specialSecondOrderQuotientEquiv G a c ε hε).symm_apply_apply x

/-- All parameter quotients as equivalences, with unchanged forward maps. -/
def specialParameterQuotientEquiv (m : ℕ) :
    (MvPolynomial (SpecialParameterIndex G a c) A ⧸ specialParameterPolynomialIdeal G a c ^ m) ≃ₐ[A]
      SpecialAmbientIdentity G a c ε hε ⧸ specialIdentityCompletionIdeal G a c ε hε ^ m :=
  AdicCompletionCoordinateEquiv.quotientEquiv (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterQuotientMap G a c ε hε)
    (fun m => (specialParameterQuotients_bijective G a c ε hε m).1) m

/-- The corrected quotient inverse retains every power transition. -/
theorem specialParameterQuotientEquiv_inverse_factor {m k : ℕ} (h : m ≤ k) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      (specialParameterQuotientEquiv G a c ε hε k).symm.toAlgHom =
    (specialParameterQuotientEquiv G a c ε hε m).symm.toAlgHom.comp
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) :=
  AdicCompletionCoordinateEquiv.inverse_factor _ _ _
    (fun h => specialParameterQuotientMap_factor G a c ε hε h) _ h

/-- A true completion-coordinate equivalence, preserving the retained forward map. -/
def specialCompletedParameterEquiv : SpecialParameterCompletion G a c ≃ₐ[A]
    SpecialAmbientCompletion G a c ε hε :=
  AdicCompletionCoordinateEquiv.equiv (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterQuotientMap G a c ε hε)
    (fun h => specialParameterQuotientMap_factor G a c ε hε h)
    (fun m => (specialParameterQuotients_bijective G a c ε hε m).1)
    (specialCompletedParameterMap G a c ε hε) (specialCompletedParameterMap_eval G a c ε hε)

/-- The entire completed forward map, including all coefficients, is unchanged. -/
theorem specialCompletedParameterEquiv_apply (x : SpecialParameterCompletion G a c) :
    specialCompletedParameterEquiv G a c ε hε x = specialCompletedParameterMap G a c ε hε x := rfl

/-- Every inverse projection is the corrected finite-quotient inverse. -/
theorem specialCompletedParameterEquiv_symm_eval (m : ℕ) (x : SpecialAmbientCompletion G a c ε hε) :
    AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m
      ((specialCompletedParameterEquiv G a c ε hε).symm x) =
        (specialParameterQuotientEquiv G a c ε hε m).symm
          (AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m x) :=
  AdicCompletionCoordinateEquiv.inverseMap_eval (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterQuotientMap G a c ε hε)
    (fun h => specialParameterQuotientMap_factor G a c ε hε h)
    (fun m => (specialParameterQuotients_bijective G a c ε hε m).1) m x

/-- Every ambient coefficient has its entire corrected inverse retained by all projections. -/
theorem specialCompletedParameterEquiv_symm_coefficient (m : ℕ)
    (r : SpecialAmbientIdentity G a c ε hε) :
    AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m
      ((specialCompletedParameterEquiv G a c ε hε).symm (specialCompletionCoefficient G a c ε hε r)) =
        (specialParameterQuotientEquiv G a c ε hε m).symm (Ideal.Quotient.mk _ r) := by
  rw [specialCompletedParameterEquiv_symm_eval]
  exact congrArg (specialParameterQuotientEquiv G a c ε hε m).symm
    (AdicCompletion.evalₐ_of (specialIdentityCompletionIdeal G a c ε hε) m r)

/-- The true corrected inverse preserves the entire A-counit. -/
theorem specialCompletedParameterEquiv_symm_point :
    (specialParameterCompletedCounit G a c ε hε).comp (specialCompletedParameterEquiv G a c ε hε).symm.toAlgHom =
      specialCompletionCounit G a c ε hε := by
  apply AlgHom.ext
  intro x
  have h := AlgHom.congr_fun (specialCompletedParameterMap_point G a c ε hε)
    ((specialCompletedParameterEquiv G a c ε hε).symm x)
  change specialCompletionCounit G a c ε hε
    (specialCompletedParameterEquiv G a c ε hε ((specialCompletedParameterEquiv G a c ε hε).symm x)) = _ at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- The unchanged forward map is genuinely bijective; no new inverse certificate. -/
theorem specialCompletedParameterMap_bijective : Function.Bijective (specialCompletedParameterMap G a c ε hε) :=
  (specialCompletedParameterEquiv G a c ε hε).bijective

/-- The originally chosen completed reverse map is ALSO bijective, retaining all its lift values. -/
theorem specialLiftedCompletionMap_bijective : Function.Bijective (specialLiftedCompletionMap G a c ε hε) :=
  (AdicCompletionCoordinateEquiv.equiv (specialIdentityCompletionIdeal G a c ε hε)
    (specialParameterPolynomialIdeal G a c) (specialLiftedQuotientMap G a c ε hε)
    (fun h => specialLiftedQuotientMap_factor G a c ε hε h)
    (fun m => (specialParameterQuotients_bijective G a c ε hε m).2)
    (specialLiftedCompletionMap G a c ε hε) (specialLiftedCompletionMap_eval G a c ε hε)).bijective

/-- All-power equivalences and corrected completed inverse, retaining same maps and points. -/
def SpecialCompletedCoordinateConclusion : Prop :=
  (∀ m, Function.Bijective (specialParameterQuotientMap G a c ε hε m) ∧
    Function.Bijective (specialLiftedQuotientMap G a c ε hε m)) ∧
  (∀ x, specialCompletedParameterEquiv G a c ε hε x = specialCompletedParameterMap G a c ε hε x) ∧
  (∀ m x, AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m
    ((specialCompletedParameterEquiv G a c ε hε).symm x) =
      (specialParameterQuotientEquiv G a c ε hε m).symm
        (AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m x)) ∧
  (specialParameterCompletedCounit G a c ε hε).comp (specialCompletedParameterEquiv G a c ε hε).symm.toAlgHom =
    specialCompletionCounit G a c ε hε ∧
  Function.Bijective (specialCompletedParameterMap G a c ε hε) ∧
  Function.Bijective (specialLiftedCompletionMap G a c ε hε)

theorem specialCompletedCoordinateConclusion : SpecialCompletedCoordinateConclusion G a c ε hε :=
  ⟨specialParameterQuotients_bijective G a c ε hε, specialCompletedParameterEquiv_apply G a c ε hε,
    specialCompletedParameterEquiv_symm_eval G a c ε hε, specialCompletedParameterEquiv_symm_point G a c ε hε,
    specialCompletedParameterMap_bijective G a c ε hε, specialLiftedCompletionMap_bijective G a c ε hε⟩

/-- Domainhood of the exact polynomial parameter completion would reflect to the special ambient ring. -/
theorem specialAmbientIdentity_domain_of_parameter_completion
    [IsDomain (SpecialParameterCompletion G a c)] :
    IsDomain (SpecialAmbientIdentity G a c ε hε) := by
  letI : IsDomain (SpecialAmbientCompletion G a c ε hε) :=
    (specialCompletedParameterEquiv G a c ε hε).symm.injective.isDomain
      (specialCompletedParameterEquiv G a c ε hε).symm.toRingHom
  exact specialAmbientIdentity_domain_of_completion G a c ε hε

/-- Special comparison reflection under the explicit parameter-completion domain hypothesis.
No domain field is constructed by the coordinate conclusion. -/
theorem specialLocalComparison_bijective_of_parameter_completion_domain
    (F : Type u) [Field F] [Algebra A F] [IsDomain A] [IsFractionRing A F]
    [IsDomain (SpecialParameterCompletion G a c)]
    (hg : GenericLocalKernelConclusion G a c F ε hε) :
    Function.Bijective (specialLocalComparison G a c ε hε) := by
  letI := specialAmbientIdentity_domain_of_parameter_completion G a c ε hε
  exact specialLocalComparison_bijective_of_domain F G a c ε hε hg

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs all-power and completed coordinate equivalences at same witnesses. -/
theorem geometricDilatationStage_specialCompletedCoordinates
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
          SpecialCompletedCoordinateConclusion G a c (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted⟩ :=
    L.geometricDilatationStage_specialLiftedAdic D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond, hlifted,
    specialCompletedCoordinateConclusion _ _ _ _ hε⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialCompletedCoordinates_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialCompletedCoordinates D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
