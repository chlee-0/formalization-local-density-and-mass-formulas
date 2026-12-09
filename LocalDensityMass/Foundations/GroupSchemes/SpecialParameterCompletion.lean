import LocalDensityMass.Foundations.LocalFields.AdicParameterComparison
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.SpecialIdentityCoordinates

/-! Completed parameters and ambient formal-smooth lifts.
No coordinate inverse, domain or smoothness hypothesis is supplied. -/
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

/-- The polynomial parameter completion, without a power-series model. -/
abbrev SpecialParameterCompletion :=
  AdicCompletion (specialParameterPolynomialIdeal G a c)
    (MvPolynomial (SpecialParameterIndex G a c) A)

/-- Finite parameter quotients at every adic power. -/
def specialParameterQuotientMap (m : ℕ) :=
  AdicParameterComparison.quotientMap (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterPolynomialMap G a c ε hε)
    (specialParameterPolynomialIdeal_map G a c ε hε).le m

@[simp] theorem specialParameterQuotientMap_mk (m : ℕ)
    (p : MvPolynomial (SpecialParameterIndex G a c) A) :
    specialParameterQuotientMap G a c ε hε m (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (specialParameterPolynomialMap G a c ε hε p) := rfl

/-- Compatibility retains all quotient classes and transition maps. -/
theorem specialParameterQuotientMap_factor {m k : ℕ} (h : m ≤ k) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      (specialParameterQuotientMap G a c ε hε k) =
    (specialParameterQuotientMap G a c ε hε m).comp
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) :=
  AdicParameterComparison.quotientMap_factor _ _ _ _ h

/-- The completed parameter map is constructed from compatible finite quotients. -/
def specialCompletedParameterMap : SpecialParameterCompletion G a c →ₐ[A]
    SpecialAmbientCompletion G a c ε hε :=
  AdicParameterComparison.completionMap (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterPolynomialMap G a c ε hε)
    (specialParameterPolynomialIdeal_map G a c ε hε).le

/-- Every adic projection agrees with the same finite quotient map. -/
theorem specialCompletedParameterMap_eval (m : ℕ) (x : SpecialParameterCompletion G a c) :
    AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m
      (specialCompletedParameterMap G a c ε hε x) =
    specialParameterQuotientMap G a c ε hε m
      (AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m x) :=
  AdicParameterComparison.completionMap_eval _ _ _ _ _ _

/-- ALL polynomial coefficients agree with the completion map. -/
theorem specialCompletedParameterMap_of (p : MvPolynomial (SpecialParameterIndex G a c) A) :
    specialCompletedParameterMap G a c ε hε
      (AdicCompletion.of (specialParameterPolynomialIdeal G a c) _ p) =
      specialParameterCompletionMap G a c ε hε p :=
  AdicParameterComparison.completionMap_of _ _ _ _ _

/-- Variables remain the centered coordinates in the same completion. -/
theorem specialCompletedParameterMap_X (i : SpecialParameterIndex G a c) :
    specialCompletedParameterMap G a c ε hε
      (AdicCompletion.of (specialParameterPolynomialIdeal G a c) _ (MvPolynomial.X i)) =
      specialCompletionCoefficient G a c ε hε
        (centeredSpecialParameter G a c ε hε i) := by
  rw [specialCompletedParameterMap_of]
  exact congrArg (specialCompletionCoefficient G a c ε hε)
    (specialParameterPolynomialMap_X G a c ε hε i)

/-- The entire parameter augmentation quotient, with the scalar actions. -/
def specialParameterResidueMap :=
  AdicParameterComparison.residueMap (specialParameterPolynomialIdeal G a c)
    (specialIdentityCompletionIdeal G a c ε hε) (specialParameterPolynomialMap G a c ε hε)
    (specialParameterPolynomialIdeal_map G a c ε hε).le

/-- The completed parameter map preserves the entire first projection. -/
theorem specialCompletedParameterMap_evalOne (x : SpecialParameterCompletion G a c) :
    AdicCompletion.evalOneₐ (specialIdentityCompletionIdeal G a c ε hε)
      (specialCompletedParameterMap G a c ε hε x) =
    specialParameterResidueMap G a c ε hε
      (AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c) x) :=
  AdicParameterComparison.completionMap_evalOne _ _ _ _ _

/-- The completed parameter counit factors through the augmentation quotient. -/
def specialParameterCompletedCounit : SpecialParameterCompletion G a c →ₐ[A] A :=
  (Ideal.quotientKerAlgEquivOfSurjective
    (SpecialIdentity.counit_surjective
      (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε)))).toAlgHom.comp
    ((specialParameterResidueMap G a c ε hε).comp
      ((AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)).restrictScalars A))

/-- The entire completed point square preserves the base-A. -/
theorem specialCompletedParameterMap_point :
    (specialCompletionCounit G a c ε hε).comp (specialCompletedParameterMap G a c ε hε) =
      specialParameterCompletedCounit G a c ε hε := by
  apply AlgHom.ext
  intro x
  exact congrArg
    (Ideal.quotientKerAlgEquivOfSurjective
      (SpecialIdentity.counit_surjective
        (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))))
    (specialCompletedParameterMap_evalOne G a c ε hε x)

/-- Every polynomial retains its A-valued point in the completed parameters. -/
theorem specialParameterCompletedCounit_of (p : MvPolynomial (SpecialParameterIndex G a c) A) :
    specialParameterCompletedCounit G a c ε hε
      (AdicCompletion.of (specialParameterPolynomialIdeal G a c) _ p) =
        SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε)
          (specialParameterPolynomialMap G a c ε hε p) := by
  rw [← specialCompletedParameterMap_point G a c ε hε]
  change specialCompletionCounit G a c ε hε
    (specialCompletedParameterMap G a c ε hε (AdicCompletion.of _ _ p)) = _
  rw [specialCompletedParameterMap_of]
  exact IdentityCompletion.counit_coefficient _ _

/-- The A-counit specifies the map into the polynomial augmentation quotient. -/
def specialParameterPointMap : SpecialAmbientIdentity G a c ε hε →ₐ[A]
    MvPolynomial (SpecialParameterIndex G a c) A ⧸ specialParameterPolynomialIdeal G a c :=
  (Algebra.ofId A _).comp (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))

/-- Ambient formal smoothness gives a lift with entire prescribed first projection.
This is not asserted to be an inverse of the completed parameter map. -/
theorem specialParameter_exists_lift :
    ∃ g : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
      ((AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)).restrictScalars A).comp g =
        specialParameterPointMap G a c ε hε :=
  specialCompletion_exists_lift G a c ε hε _ (specialParameterPointMap G a c ε hε)

/-- This point lift agrees with the ambient first projection after comparison. -/
theorem specialParameterPointMap_square :
    (specialParameterResidueMap G a c ε hε).comp (specialParameterPointMap G a c ε hε) =
      Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε) := by
  apply AlgHom.ext
  intro r
  change specialParameterResidueMap G a c ε hε
    (algebraMap A _ (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) r)) =
      Ideal.Quotient.mk _ r
  rw [(specialParameterResidueMap G a c ε hε).commutes]
  change Ideal.Quotient.mk (specialIdentityCompletionIdeal G a c ε hε)
    (algebraMap A (SpecialAmbientIdentity G a c ε hε)
      (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) r)) = Ideal.Quotient.mk _ r
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε)
    (algebraMap A _ (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε) r) - r) = 0
  simp

/-- The formal-smooth lift has a genuine first-projection section law after comparison. -/
theorem specialParameter_exists_lift_square :
    ∃ g : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
      ((AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)).restrictScalars A).comp g =
        specialParameterPointMap G a c ε hε ∧
      ((AdicCompletion.evalOneₐ (specialIdentityCompletionIdeal G a c ε hε)).restrictScalars A).comp
        ((specialCompletedParameterMap G a c ε hε).comp g) =
          Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε) := by
  obtain ⟨g, hg⟩ := specialParameter_exists_lift G a c ε hε
  refine ⟨g, hg, ?_⟩
  apply AlgHom.ext
  intro r
  change AdicCompletion.evalOneₐ _ (specialCompletedParameterMap G a c ε hε (g r)) = _
  have hgr := AlgHom.congr_fun hg r
  change AdicCompletion.evalOneₐ _ (g r) = specialParameterPointMap G a c ε hε r at hgr
  exact (specialCompletedParameterMap_evalOne G a c ε hε (g r)).trans
    ((congrArg (specialParameterResidueMap G a c ε hε) hgr).trans
      (AlgHom.congr_fun (specialParameterPointMap_square G a c ε hε) r))

/-- Same maps, all quotient classes and completion projections, and a derived point lift. -/
def SpecialParameterCompletionConclusion : Prop :=
  (∀ m (p : MvPolynomial (SpecialParameterIndex G a c) A),
    specialParameterQuotientMap G a c ε hε m (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (specialParameterPolynomialMap G a c ε hε p)) ∧
  (∀ m (x : SpecialParameterCompletion G a c),
    AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) m
      (specialCompletedParameterMap G a c ε hε x) =
    specialParameterQuotientMap G a c ε hε m
      (AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) m x)) ∧
  (∀ p, specialCompletedParameterMap G a c ε hε
      (AdicCompletion.of (specialParameterPolynomialIdeal G a c) _ p) =
      specialParameterCompletionMap G a c ε hε p) ∧
  (specialCompletionCounit G a c ε hε).comp (specialCompletedParameterMap G a c ε hε) =
    specialParameterCompletedCounit G a c ε hε ∧
  ∃ g : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
    ((AdicCompletion.evalOneₐ (specialParameterPolynomialIdeal G a c)).restrictScalars A).comp g =
      specialParameterPointMap G a c ε hε ∧
    ((AdicCompletion.evalOneₐ (specialIdentityCompletionIdeal G a c ε hε)).restrictScalars A).comp
      ((specialCompletedParameterMap G a c ε hε).comp g) =
        Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε)

theorem specialParameterCompletionConclusion : SpecialParameterCompletionConclusion G a c ε hε :=
  ⟨specialParameterQuotientMap_mk G a c ε hε, specialCompletedParameterMap_eval G a c ε hε,
    specialCompletedParameterMap_of G a c ε hε, specialCompletedParameterMap_point G a c ε hε,
    specialParameter_exists_lift_square G a c ε hε⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs quotient and completed parameter maps with point lifts at same witnesses. -/
theorem geometricDilatationStage_specialParameterCompletion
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
          SpecialParameterCompletionConclusion G a c (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates⟩ :=
    L.geometricDilatationStage_specialIdentityCoordinates D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates,
    specialParameterCompletionConclusion _ _ _ _ hε⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialParameterCompletion_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialParameterCompletion D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
