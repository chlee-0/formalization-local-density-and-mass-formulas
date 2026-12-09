import LocalDensityMass.Foundations.CommutativeAlgebra.AugmentationIdealGeneration
import LocalDensityMass.Foundations.CommutativeAlgebra.PolynomialCompletionDomain
import LocalDensityMass.Foundations.FiniteGroups.SecondOrderParameters
import LocalDensityMass.Foundations.LocalFields.AdicQuotientAutomorphism
import LocalDensityMass.Foundations.LocalFields.LiftedAdicComparison

/-! A formally smooth noetherian local algebra over a field, with augmentation and essentially finite type, injects into constructed polynomial
completion coordinates. Domainhood is derived, not assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AugmentedSmoothLocalDomain
open AffineEtaleReduction
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
variable (ε : R →ₐ[K] K)
variable [Algebra.EssFiniteType K R]

abbrev pointIdeal := IdentityDifferential.augmentationIdeal R ε

/-- Essentially finite type supplies the finite point conormal module. -/
theorem conormal_finite : Module.Finite K (pointIdeal ε).Cotangent := by
  letI : Module.Finite K (IdentityDifferential.Module R ε) := by
    unfold IdentityDifferential.Module
    infer_instance
  exact Module.Finite.equiv (IdentityDifferential.cotangentEquiv R ε)

abbrev ParameterIndex := Fin (Module.finrank K (pointIdeal ε).Cotangent)

/-- The finite conormal basis is constructed, rather than supplied as a coordinate certificate. -/
def conormalBasis : Module.Basis (ParameterIndex ε) K (pointIdeal ε).Cotangent := by
  letI := conormal_finite ε
  exact Module.finBasis K _

/-- Preimages of the conormal basis. -/
def parameter (i : ParameterIndex ε) : pointIdeal ε :=
  Classical.choose (Ideal.toCotangent_surjective (pointIdeal ε) (conormalBasis ε i))

theorem parameter_class (i : ParameterIndex ε) :
    conormalBasis ε i = Ideal.toCotangent _ (parameter ε i) :=
  (Classical.choose_spec (Ideal.toCotangent_surjective (pointIdeal ε) (conormalBasis ε i))).symm

variable [IsLocalRing R] [IsNoetherianRing R] [Algebra.FormallySmooth K R]

omit [Algebra.FormallySmooth K R] in
/-- Local Nakayama derives entire ideal generation by the constructed parameters. -/
theorem ideal_span : pointIdeal ε = Ideal.span (Set.range (fun i => (parameter ε i : R))) :=
  AugmentationIdealGeneration.eq_span ε (parameter ε) (conormalBasis ε) (parameter_class ε)

abbrev Polynomial := MvPolynomial (ParameterIndex ε) K
abbrev variableIdeal := SecondOrderParameters.variableIdeal (A := K) (ι := ParameterIndex ε)
abbrev Completion := AdicCompletion (variableIdeal ε) (Polynomial ε)

/-- Genuine formal smoothness constructs the lift with all prescribed second-order coordinates. -/
def lift : R →ₐ[K] Completion ε :=
  Classical.choose (SecondOrderParameters.exists_secondOrderLift ε (conormalBasis ε))

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem lift_second : ((AdicCompletion.evalₐ (variableIdeal ε) 2).restrictScalars K).comp (lift ε) =
    SecondOrderParameters.taylorMap ε (conormalBasis ε) :=
  Classical.choose_spec (SecondOrderParameters.exists_secondOrderLift ε (conormalBasis ε))

/-- The whole augmentation filtration follows from its derived entire generators. -/
theorem lift_point_zero (r : R) (hr : r ∈ pointIdeal ε) :
    AdicCompletion.evalOneₐ (variableIdeal ε) (lift ε r) = 0 := by
  have hi : pointIdeal ε ≤ RingHom.ker
      (((AdicCompletion.evalOneₐ (variableIdeal ε)).restrictScalars K).comp (lift ε)).toRingHom := by
    rw [ideal_span, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change AdicCompletion.evalOneₐ (variableIdeal ε) (lift ε (parameter ε i)) = 0
    have ht := AlgHom.congr_fun (lift_second ε) (parameter ε i)
    change AdicCompletion.evalₐ (variableIdeal ε) 2 (lift ε (parameter ε i)) = _ at ht
    have hp := ht.trans (SecondOrderParameters.taylorMap_parameter ε (conormalBasis ε)
      (parameter ε) (parameter_class ε) i)
    rw [← LiftedAdicComparison.factor_evalOne (variableIdeal ε) (by decide : 2 ≠ 0),
      hp, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  exact hi hr

/-- The forward quotient maps are the polynomial parameter maps. -/
def forward (m : ℕ) := AdicParameterComparison.quotientMap (variableIdeal ε) (pointIdeal ε)
  (SecondOrderParameters.parameterMap ε (parameter ε))
  (SecondOrderParameters.parameterMap_ideal_le ε (parameter ε)) m

/-- The chosen lift descends to every augmentation-power quotient. -/
def reverse (m : ℕ) := LiftedAdicComparison.quotientMap (variableIdeal ε) (pointIdeal ε)
  (lift ε) (lift_point_zero ε) m

/-- The second quotient is the constructed literal Taylor inverse. -/
theorem reverse_two : reverse ε 2 =
    SecondOrderParameters.inverseMap ε (conormalBasis ε) := by
  apply Ideal.Quotient.algHom_ext
  ext r
  exact AlgHom.congr_fun (lift_second ε) r

/-- All quotient maps are bijective through nilpotent composite automorphisms. -/
theorem quotient_bijective (m : ℕ) : Function.Bijective (forward ε m) ∧ Function.Bijective (reverse ε m) := by
  apply AdicQuotientComparison.bijective (variableIdeal ε) (pointIdeal ε) (forward ε) (reverse ε)
    (fun h => AdicParameterComparison.quotientMap_factor _ _ _ _ h)
    (fun h => LiftedAdicComparison.quotientMap_factor _ _ _ _ h) ?_ ?_ m
  · apply AlgHom.ext
    intro x
    rw [AlgHom.comp_apply, reverse_two]
    exact (SecondOrderParameters.quotientEquiv ε (conormalBasis ε) (parameter ε)
      (parameter_class ε)).apply_symm_apply x
  · apply AlgHom.ext
    intro x
    rw [AlgHom.comp_apply, reverse_two]
    exact (SecondOrderParameters.quotientEquiv ε (conormalBasis ε) (parameter ε)
      (parameter_class ε)).symm_apply_apply x

/-- Krull separation and all quotient injections make the constructed lift injective. -/
theorem lift_injective : Function.Injective (lift ε) := by
  intro x y h
  apply IdentityCompletion.coefficient_injective ε
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [IdentityCompletion.coefficient_apply, IdentityCompletion.coefficient_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  apply (quotient_bijective ε m).2.injective
  change AdicCompletion.evalₐ (variableIdeal ε) m (lift ε x) =
    AdicCompletion.evalₐ (variableIdeal ε) m (lift ε y)
  rw [h]

include ε in
/-- Domainhood of the exact noetherian local smooth point is SOURCE-derived. -/
theorem domain : IsDomain R := by
  letI : IsDomain (Completion ε) := PolynomialCompletionDomain.isDomain
  exact (lift_injective ε).isDomain (lift ε)

end LocalDensityMass.AugmentedSmoothLocalDomain
