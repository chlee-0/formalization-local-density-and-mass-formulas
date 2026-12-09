import LocalDensityMass.Foundations.LocalFields.LiftedAdicComparison
import LocalDensityMass.Foundations.FiniteGroups.SpecialSecondOrder

/-! Filtered quotient and completed reverse maps at the same points.
Higher-order inverse and source domain/smoothness are not assumed. -/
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

/-- An ambient completion lift chosen from the proved second-order construction. -/
def specialAdicLift : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c :=
  Classical.choose (specialSecondOrder_exists_lift G a c ε hε)

/-- The chosen lift retains the entire prescribed second projection. -/
theorem specialAdicLift_second :
    ((AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2).restrictScalars A).comp
      (specialAdicLift G a c ε hε) = specialSecondOrderMap G a c ε hε :=
  Classical.choose_spec (specialSecondOrder_exists_lift G a c ε hε)

/-- Entire ideal generation derives the augmentation filtration of the chosen lift. -/
theorem specialAdicLift_point_zero (r : SpecialAmbientIdentity G a c ε hε)
    (hr : r ∈ specialIdentityCompletionIdeal G a c ε hε) :
    AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)
      (specialAdicLift G a c ε hε r) = 0 := by
  have hi : specialIdentityCompletionIdeal G a c ε hε ≤
      RingHom.ker (((AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)).restrictScalars A).comp
        (specialAdicLift G a c ε hε)).toRingHom := by
    rw [specialIdentityCompletionIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)
      (specialAdicLift G a c ε hε (centeredSpecialParameter G a c ε hε i)) = 0
    have ht := AlgHom.congr_fun (specialAdicLift_second G a c ε hε)
      (centeredSpecialParameter G a c ε hε i)
    change AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2
      (specialAdicLift G a c ε hε (centeredSpecialParameter G a c ε hε i)) = _ at ht
    have hp := ht.trans (specialSecondOrderMap_parameter G a c ε hε i)
    rw [← LiftedAdicComparison.factor_evalOne (specialParameterPolynomialIdeal G a c)
      (by decide : 2 ≠ 0), hp, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  exact hi hr

/-- Inverse candidate on every augmentation-power quotient, including zero. -/
def specialLiftedQuotientMap (m : ℕ) :=
  LiftedAdicComparison.quotientMap (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialAdicLift G a c ε hε)
    (specialAdicLift_point_zero G a c ε hε) m

/-- Every literal special-local coefficient keeps its originally constructed lift value. -/
theorem specialLiftedQuotientMap_mk (m : ℕ) (r : SpecialAmbientIdentity G a c ε hε) :
    specialLiftedQuotientMap G a c ε hε m (Ideal.Quotient.mk _ r) =
      AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m (specialAdicLift G a c ε hε r) := rfl

/-- All inverse-candidate quotient maps commute with the retained power transitions. -/
theorem specialLiftedQuotientMap_factor {m k : ℕ} (h : m ≤ k) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      (specialLiftedQuotientMap G a c ε hε k) =
      (specialLiftedQuotientMap G a c ε hε m).comp
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) :=
  LiftedAdicComparison.quotientMap_factor _ _ _ _ h

/-- The second quotient is the same proved square-quotient inverse. -/
theorem specialLiftedQuotientMap_two : specialLiftedQuotientMap G a c ε hε 2 =
    (specialSecondOrderQuotientEquiv G a c ε hε).symm.toAlgHom := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro r
  change AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2
    (specialAdicLift G a c ε hε r) = (specialSecondOrderQuotientEquiv G a c ε hε).symm (Ideal.Quotient.mk _ r)
  exact (AlgHom.congr_fun (specialAdicLift_second G a c ε hε) r).trans
    (specialSecondOrderQuotientEquiv_symm_mk G a c ε hε r).symm

/-- The map from ambient completion back to completed parameters. -/
def specialLiftedCompletionMap : SpecialAmbientCompletion G a c ε hε →ₐ[A]
    SpecialParameterCompletion G a c :=
  LiftedAdicComparison.completionMap (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialAdicLift G a c ε hε)
    (specialAdicLift_point_zero G a c ε hε)

/-- All completion projections are the descended quotient maps. -/
theorem specialLiftedCompletionMap_eval (m : ℕ) (x : SpecialAmbientCompletion G a c ε hε) :
    AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m
      (specialLiftedCompletionMap G a c ε hε x) =
    specialLiftedQuotientMap G a c ε hε m
      (AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m x) :=
  LiftedAdicComparison.completionMap_eval _ _ _ _ _ _

/-- All ambient coefficients retain the chosen formal-smooth lift. -/
theorem specialLiftedCompletionMap_coefficient (r : SpecialAmbientIdentity G a c ε hε) :
    specialLiftedCompletionMap G a c ε hε (specialCompletionCoefficient G a c ε hε r) =
      specialAdicLift G a c ε hε r :=
  LiftedAdicComparison.completionMap_of _ _ _ _ _

/-- The completed comparison followed by the lifted map is identity at entire second projection. -/
theorem specialLiftedCompletion_section_two (x : SpecialAmbientCompletion G a c ε hε) :
    AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2
      (specialCompletedParameterMap G a c ε hε (specialLiftedCompletionMap G a c ε hε x)) =
        AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2 x := by
  have ht := specialLiftedQuotientMap_two G a c ε hε
  have h := specialCompletedParameterMap_eval G a c ε hε 2 (specialLiftedCompletionMap G a c ε hε x)
  exact h.trans (by
    rw [specialLiftedCompletionMap_eval G a c ε hε 2 x, ht]
    rw [← specialSecondOrderQuotientEquiv_apply G a c ε hε]
    exact (specialSecondOrderQuotientEquiv G a c ε hε).apply_symm_apply _)

/-- Both completed comparison maps are inverse at entire second projection. -/
theorem specialLiftedCompletion_retraction_two (x : SpecialParameterCompletion G a c) :
    AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2
      (specialLiftedCompletionMap G a c ε hε (specialCompletedParameterMap G a c ε hε x)) =
        AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2 x := by
  have ht := specialLiftedQuotientMap_two G a c ε hε
  have h := specialLiftedCompletionMap_eval G a c ε hε 2 (specialCompletedParameterMap G a c ε hε x)
  exact h.trans (by
    rw [specialCompletedParameterMap_eval G a c ε hε 2 x, ht]
    rw [← specialSecondOrderQuotientEquiv_apply G a c ε hε]
    exact (specialSecondOrderQuotientEquiv G a c ε hε).symm_apply_apply _)

/-- The lifted completed map preserves the entire A-counit. -/
theorem specialLiftedCompletionMap_point :
    (specialParameterCompletedCounit G a c ε hε).comp (specialLiftedCompletionMap G a c ε hε) =
      specialCompletionCounit G a c ε hε := by
  apply AlgHom.ext
  intro x
  have he : AdicCompletion.evalOneₐ (specialIdentityCompletionIdeal G a c ε hε)
      (specialCompletedParameterMap G a c ε hε (specialLiftedCompletionMap G a c ε hε x)) =
        AdicCompletion.evalOneₐ (specialIdentityCompletionIdeal G a c ε hε) x := by
    exact (LiftedAdicComparison.factor_evalOne _ (by decide : 2 ≠ 0) _).symm.trans
      ((congrArg (Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0)))
        (specialLiftedCompletion_section_two G a c ε hε x)).trans
          (LiftedAdicComparison.factor_evalOne _ (by decide : 2 ≠ 0) _))
  have hc := congrArg (Ideal.quotientKerAlgEquivOfSurjective
    (SpecialIdentity.counit_surjective (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε)))) he
  have hp := AlgHom.congr_fun (specialCompletedParameterMap_point G a c ε hε)
    (specialLiftedCompletionMap G a c ε hε x)
  exact hp.symm.trans hc

/-- Filtration/quotient/completion maps and second-projection inverse laws, without a whole inverse. -/
def SpecialLiftedAdicConclusion : Prop :=
  (∀ r ∈ specialIdentityCompletionIdeal G a c ε hε,
    AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c) (specialAdicLift G a c ε hε r) = 0) ∧
  (∀ m r, specialLiftedQuotientMap G a c ε hε m (Ideal.Quotient.mk _ r) =
    AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m (specialAdicLift G a c ε hε r)) ∧
  (∀ m x, AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m
    (specialLiftedCompletionMap G a c ε hε x) = specialLiftedQuotientMap G a c ε hε m
      (AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m x)) ∧
  (∀ r, specialLiftedCompletionMap G a c ε hε (specialCompletionCoefficient G a c ε hε r) =
    specialAdicLift G a c ε hε r) ∧
  (specialParameterCompletedCounit G a c ε hε).comp (specialLiftedCompletionMap G a c ε hε) =
    specialCompletionCounit G a c ε hε ∧
  (∀ x, AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2
    (specialCompletedParameterMap G a c ε hε (specialLiftedCompletionMap G a c ε hε x)) =
      AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2 x) ∧
  (∀ x, AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2
    (specialLiftedCompletionMap G a c ε hε (specialCompletedParameterMap G a c ε hε x)) =
      AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2 x)

theorem specialLiftedAdicConclusion : SpecialLiftedAdicConclusion G a c ε hε :=
  ⟨specialAdicLift_point_zero G a c ε hε, specialLiftedQuotientMap_mk G a c ε hε,
    specialLiftedCompletionMap_eval G a c ε hε, specialLiftedCompletionMap_coefficient G a c ε hε,
    specialLiftedCompletionMap_point G a c ε hε, specialLiftedCompletion_section_two G a c ε hε,
    specialLiftedCompletion_retraction_two G a c ε hε⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source derives filtered quotient maps and completed lift at same witnesses. -/
theorem geometricDilatationStage_specialLiftedAdic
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
          SpecialLiftedAdicConclusion G a c (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond⟩ :=
    L.geometricDilatationStage_specialSecondOrder D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters, hsecond,
    specialLiftedAdicConclusion _ _ _ _ hε⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialLiftedAdic_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialLiftedAdic D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
