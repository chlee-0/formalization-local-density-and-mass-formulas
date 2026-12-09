import LocalDensityMass.Foundations.FiniteGroups.SecondOrderParameters
import LocalDensityMass.Foundations.GroupSchemes.SpecialParameterCompletion

/-! Second-order coordinate equivalence and prescribed completed lift.
The entire completion inverse/domain and smoothness remain open. -/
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

/-- The explicit second-order map uses the constructed conormal basis. -/
def specialSecondOrderMap : SpecialAmbientIdentity G a c ε hε →ₐ[A]
    MvPolynomial (SpecialParameterIndex G a c) A ⧸ specialParameterPolynomialIdeal G a c ^ 2 := by
  classical
  exact SecondOrderParameters.taylorMap
    (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))
    (specialParameterConormalBasis G a c ε hε)

/-- Both second-order quotients are equivalent, without a coordinate certificate. -/
def specialSecondOrderQuotientEquiv :
    (MvPolynomial (SpecialParameterIndex G a c) A ⧸ specialParameterPolynomialIdeal G a c ^ 2) ≃ₐ[A]
      SpecialAmbientIdentity G a c ε hε ⧸ specialIdentityCompletionIdeal G a c ε hε ^ 2 := by
  classical
  exact SecondOrderParameters.quotientEquiv
    (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))
    (specialParameterConormalBasis G a c ε hε) (centeredSpecialParameter G a c ε hε)
    (specialParameterConormalBasis_apply G a c ε hε)

/-- The constructed equivalence's entire forward map is the retained parameter quotient. -/
theorem specialSecondOrderQuotientEquiv_apply
    (x : MvPolynomial (SpecialParameterIndex G a c) A ⧸ specialParameterPolynomialIdeal G a c ^ 2) :
    specialSecondOrderQuotientEquiv G a c ε hε x = specialParameterQuotientMap G a c ε hε 2 x := by
  classical
  rfl

/-- All square-quotient classes retain the explicit counit and inverse linear terms. -/
theorem specialSecondOrderQuotientEquiv_symm_mk (r : SpecialAmbientIdentity G a c ε hε) :
    (specialSecondOrderQuotientEquiv G a c ε hε).symm (Ideal.Quotient.mk _ r) =
      specialSecondOrderMap G a c ε hε r := by
  classical
  rfl

/-- The explicit inverse linear map retains every centered coordinate. -/
theorem specialSecondOrderMap_parameter (i : SpecialParameterIndex G a c) :
    specialSecondOrderMap G a c ε hε (centeredSpecialParameter G a c ε hε i) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  classical
  exact SecondOrderParameters.taylorMap_parameter _ _ _
    (specialParameterConormalBasis_apply G a c ε hε) i

/-- The entire second-order map is a section of the retained comparison. -/
theorem specialSecondOrderMap_square :
    (specialParameterQuotientMap G a c ε hε 2).comp (specialSecondOrderMap G a c ε hε) =
      Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε ^ 2) := by
  classical
  exact SecondOrderParameters.quotientMap_taylorMap _ _ _
    (specialParameterConormalBasis_apply G a c ε hε)

/-- Genuine ambient formal smoothness lifts ALL prescribed second-order coordinates. -/
theorem specialSecondOrder_exists_lift :
    ∃ l : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
      ((AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2).restrictScalars A).comp l =
        specialSecondOrderMap G a c ε hε := by
  classical
  letI := specialAmbientIdentity_formallySmooth G a c ε hε
  exact SecondOrderParameters.exists_secondOrderLift
    (SpecialIdentity.localCounit (specialAmbientCounit G a c ε hε))
    (specialParameterConormalBasis G a c ε hε)

/-- The completed lift has the entire second-projection section law after comparison. -/
theorem specialSecondOrder_exists_lift_square :
    ∃ l : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
      ((AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2).restrictScalars A).comp l =
        specialSecondOrderMap G a c ε hε ∧
      ((AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2).restrictScalars A).comp
        ((specialCompletedParameterMap G a c ε hε).comp l) =
          Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε ^ 2) := by
  obtain ⟨l, hl⟩ := specialSecondOrder_exists_lift G a c ε hε
  refine ⟨l, hl, ?_⟩
  apply AlgHom.ext
  intro r
  exact (specialCompletedParameterMap_eval G a c ε hε 2 (l r)).trans
    ((congrArg (specialParameterQuotientMap G a c ε hε 2) (AlgHom.congr_fun hl r)).trans
      (AlgHom.congr_fun (specialSecondOrderMap_square G a c ε hε) r))

/-- The second-order equivalence and derived lift, retaining entire maps and classes. -/
def SpecialSecondOrderConclusion : Prop :=
  (∀ x, specialSecondOrderQuotientEquiv G a c ε hε x =
    specialParameterQuotientMap G a c ε hε 2 x) ∧
  (∀ r, (specialSecondOrderQuotientEquiv G a c ε hε).symm (Ideal.Quotient.mk _ r) =
    specialSecondOrderMap G a c ε hε r) ∧
  (∀ i, specialSecondOrderMap G a c ε hε (centeredSpecialParameter G a c ε hε i) =
    Ideal.Quotient.mk _ (MvPolynomial.X i)) ∧
  (specialParameterQuotientMap G a c ε hε 2).comp (specialSecondOrderMap G a c ε hε) =
    Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε ^ 2) ∧
  ∃ l : SpecialAmbientIdentity G a c ε hε →ₐ[A] SpecialParameterCompletion G a c,
    ((AdicCompletion.evalₐ (specialParameterPolynomialIdeal G a c) 2).restrictScalars A).comp l =
      specialSecondOrderMap G a c ε hε ∧
    ((AdicCompletion.evalₐ (specialIdentityCompletionIdeal G a c ε hε) 2).restrictScalars A).comp
      ((specialCompletedParameterMap G a c ε hε).comp l) =
        Ideal.Quotient.mkₐ A (specialIdentityCompletionIdeal G a c ε hε ^ 2)

theorem specialSecondOrderConclusion : SpecialSecondOrderConclusion G a c ε hε :=
  ⟨specialSecondOrderQuotientEquiv_apply G a c ε hε,
    specialSecondOrderQuotientEquiv_symm_mk G a c ε hε, specialSecondOrderMap_parameter G a c ε hε,
    specialSecondOrderMap_square G a c ε hε, specialSecondOrder_exists_lift_square G a c ε hε⟩

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every zero-defect source constructs second-order equivalence and completion lift at same witnesses. -/
theorem geometricDilatationStage_specialSecondOrder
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
          SpecialSecondOrderConclusion G a c (counit (A := A) B.carrier) hε := by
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
  obtain ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters⟩ :=
    L.geometricDilatationStage_specialParameterCompletion D m hz
  exact ⟨r, a, c, hε, hr, hbase, hgen, hsmooth, hkernel, hspecial, hcompletion, hcoordinates, hparameters,
    specialSecondOrderConclusion _ _ _ _ hε⟩

/-- Numerical termination constructs special-identity comparisons. -/
def geometricDilatationStage_specialSecondOrder_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :=
  L.geometricDilatationStage_specialSecondOrder D m
    (L.geometricDilatationStage_identityDefect_eq_zero_of_initial_le D m hm)

end LocalDensityMass.BasedLattice
