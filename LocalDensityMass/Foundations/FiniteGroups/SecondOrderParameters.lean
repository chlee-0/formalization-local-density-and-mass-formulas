import LocalDensityMass.Foundations.GroupSchemes.IdentityCompletion
import LocalDensityMass.Foundations.LocalFields.AdicParameterComparison

/-! Second-order parameters from an augmentation conormal basis.
All scalar values are centered over A. The variable ideal has square zero only
in its square quotient. -/
noncomputable section
namespace LocalDensityMass.SecondOrderParameters
open AffineEtaleReduction
universe u
variable {A R : Type u} {ι : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι]
variable (ε : R →ₐ[A] A)

abbrev Polynomial := MvPolynomial ι A

def variableIdeal : Ideal (Polynomial (A := A) (ι := ι)) :=
  Ideal.span (Set.range (MvPolynomial.X (R := A)))

abbrev Ring := Polynomial (A := A) (ι := ι) ⧸ variableIdeal (A := A) (ι := ι) ^ 2

variable (b : Module.Basis ι A (IdentityDifferential.augmentationIdeal R ε).Cotangent)

/-- The linear coordinate polynomial of a conormal class. -/
def coordinatePolynomial : (IdentityDifferential.augmentationIdeal R ε).Cotangent →ₗ[A]
    Polynomial (A := A) (ι := ι) := b.constr A MvPolynomial.X

/-- Every coordinate polynomial belongs to the entire variable ideal. -/
theorem coordinatePolynomial_mem (x : (IdentityDifferential.augmentationIdeal R ε).Cotangent) :
    coordinatePolynomial ε b x ∈ variableIdeal (A := A) (ι := ι) := by
  classical
  rw [coordinatePolynomial, Module.Basis.constr_apply_fintype]
  apply Ideal.sum_mem
  intro i hi
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The linear part in the variable-square quotient. -/
def linearPart : (IdentityDifferential.augmentationIdeal R ε).Cotangent →ₗ[A]
    Ring (A := A) (ι := ι) :=
  (Ideal.Quotient.mkₐ A (variableIdeal (A := A) (ι := ι) ^ 2)).toLinearMap.comp
    (coordinatePolynomial ε b)

/-- Products of ALL linear parts vanish by membership in the literal ideal square. -/
theorem linearPart_mul_zero (x y : (IdentityDifferential.augmentationIdeal R ε).Cotangent) :
    linearPart ε b x * linearPart ε b y = 0 := by
  change Ideal.Quotient.mk _ (coordinatePolynomial ε b x) *
    Ideal.Quotient.mk _ (coordinatePolynomial ε b y) = 0
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [pow_two] using Ideal.mul_mem_mul
    (coordinatePolynomial_mem ε b x) (coordinatePolynomial_mem ε b y)

/-- The counit plus its conormal linear coordinates is multiplicative modulo square. -/
def taylorMap : R →ₐ[A] Ring (A := A) (ι := ι) where
  toFun r := algebraMap A _ (ε r) + linearPart ε b (IdentityDifferential.cotangentD R ε r)
  map_zero' := by
    have h := IdentityDifferential.cotangentD_algebraMap R ε (0 : A)
    have hz : IdentityDifferential.cotangentD R ε 0 = 0 := by simpa using h
    simp [hz]
  map_one' := by
    have h := IdentityDifferential.cotangentD_algebraMap R ε (1 : A)
    simpa using congrArg (fun x => (1 : Ring (A := A) (ι := ι)) + linearPart ε b x) h
  map_add' r s := by simp only [map_add, IdentityDifferential.cotangentD_add]; abel
  map_mul' r s := by
    simp only [map_mul, IdentityDifferential.cotangentD_mul, map_add, map_smul,
      Algebra.smul_def]
    have h := linearPart_mul_zero ε b
      (IdentityDifferential.cotangentD R ε r) (IdentityDifferential.cotangentD R ε s)
    rw [add_mul, mul_add, mul_add, h]
    ring
  commutes' a := by simp

@[simp] theorem taylorMap_apply (r : R) :
    taylorMap ε b r = algebraMap A _ (ε r) +
      linearPart ε b (IdentityDifferential.cotangentD R ε r) := rfl

variable (g : ι → IdentityDifferential.augmentationIdeal R ε)
  (hb : ∀ i, b i = Ideal.toCotangent _ (g i))

/-- The retained parameter map into the augmented algebra. -/
def parameterMap : Polynomial (A := A) (ι := ι) →ₐ[A] R :=
  MvPolynomial.aeval (fun i => (g i : R))

omit [Fintype ι] in
theorem parameterMap_ideal_le :
    (variableIdeal (A := A) (ι := ι)).map (parameterMap ε g).toRingHom ≤
      IdentityDifferential.augmentationIdeal R ε := by
  rw [variableIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change parameterMap ε g (MvPolynomial.X i) ∈ _
  rw [parameterMap, MvPolynomial.aeval_X]
  exact (g i).property

/-- The parameter map on the variable-square quotient. -/
def quotientMap := AdicParameterComparison.quotientMap
  (variableIdeal (A := A) (ι := ι)) (IdentityDifferential.augmentationIdeal R ε)
  (parameterMap ε g) (parameterMap_ideal_le ε g) 2

/-- The conormal basis gives a lift of each conormal class into the ideal. -/
def conormalSection : (IdentityDifferential.augmentationIdeal R ε).Cotangent →ₗ[A]
    IdentityDifferential.augmentationIdeal R ε := b.constr A g

omit [Fintype ι] in
include hb in
/-- The entire conormal section is a right inverse of the quotient map. -/
theorem conormalSection_class (x : (IdentityDifferential.augmentationIdeal R ε).Cotangent) :
    Ideal.toCotangent _ (conormalSection ε b g x) = x := by
  have h : ((Ideal.toCotangent (IdentityDifferential.augmentationIdeal R ε)).restrictScalars A).comp
      (conormalSection ε b g) = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, conormalSection, Module.Basis.constr_basis, LinearMap.id_apply]
    exact (hb i).symm
  exact LinearMap.congr_fun h x

/-- The parameter map retains every linear coordinate polynomial. -/
theorem parameterMap_coordinatePolynomial (x : (IdentityDifferential.augmentationIdeal R ε).Cotangent) :
    parameterMap ε g (coordinatePolynomial ε b x) = (conormalSection ε b g x : R) := by
  classical
  simp only [coordinatePolynomial, conormalSection, Module.Basis.constr_apply_fintype,
    map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  congr 1
  funext i
  simp [parameterMap]

include hb in
/-- The entire constant-plus-linear approximation has square error in the augmentation ideal. -/
theorem square_error (r : R) :
    (r - algebraMap A R (ε r)) - parameterMap ε g
      (coordinatePolynomial ε b (IdentityDifferential.cotangentD R ε r)) ∈
        IdentityDifferential.augmentationIdeal R ε ^ 2 := by
  rw [parameterMap_coordinatePolynomial ε b g]
  have h := conormalSection_class ε b g hb (IdentityDifferential.cotangentD R ε r)
  exact (Ideal.toCotangent_eq _).mp h.symm

include hb in
/-- The literal second-order parameter map is an entire right inverse after comparison. -/
theorem quotientMap_taylorMap : (quotientMap ε g).comp (taylorMap ε b) =
    Ideal.Quotient.mkₐ A (IdentityDifferential.augmentationIdeal R ε ^ 2) := by
  apply AlgHom.ext
  intro r
  change quotientMap ε g (algebraMap A _ (ε r) +
    Ideal.Quotient.mk _ (coordinatePolynomial ε b (IdentityDifferential.cotangentD R ε r))) = _
  rw [map_add, (quotientMap ε g).commutes]
  change Ideal.Quotient.mk (IdentityDifferential.augmentationIdeal R ε ^ 2) (algebraMap A R (ε r)) +
    Ideal.Quotient.mk _ (parameterMap ε g
      (coordinatePolynomial ε b (IdentityDifferential.cotangentD R ε r))) =
        Ideal.Quotient.mk (IdentityDifferential.augmentationIdeal R ε ^ 2) r
  rw [← map_add, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have h := (IdentityDifferential.augmentationIdeal R ε ^ 2).neg_mem (square_error ε b g hb r)
  convert h using 1
  ring

include hb in
/-- Every centered parameter is sent back to its variable class. -/
theorem taylorMap_parameter (i : ι) : taylorMap ε b (g i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  have hz : ε (g i) = 0 := (g i).property
  have hc : IdentityDifferential.cotangentD R ε (g i) = b i := by
    rw [hb i]
    unfold IdentityDifferential.cotangentD
    congr 1
    apply Subtype.ext
    simp [IdentityDifferential.centered, hz]
  rw [taylorMap_apply, hz, hc, map_zero, zero_add]
  change Ideal.Quotient.mk _ (coordinatePolynomial ε b (b i)) = _
  rw [coordinatePolynomial, Module.Basis.constr_basis]

include hb in
/-- The second-order map also retains the entire polynomial comparison. -/
theorem taylorMap_parameterMap : (taylorMap ε b).comp (parameterMap ε g) =
    Ideal.Quotient.mkₐ A (variableIdeal (A := A) (ι := ι) ^ 2) := by
  apply MvPolynomial.algHom_ext
  intro i
  simpa [parameterMap] using taylorMap_parameter ε b g hb i

/-- The Taylor map kills the entire augmentation square. -/
theorem taylorMap_square_zero {r : R}
    (hr : r ∈ IdentityDifferential.augmentationIdeal R ε ^ 2) : taylorMap ε b r = 0 := by
  rw [pow_two] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx y hy
    have hx' : ε x = 0 := hx
    have hy' : ε y = 0 := hy
    rw [map_mul, taylorMap_apply, taylorMap_apply, hx', hy', map_zero, zero_add]
    rw [zero_add]
    exact linearPart_mul_zero ε b _ _
  · intro x y hx hy
    rw [map_add, hx, hy, zero_add]

/-- The inverse map on the entire augmentation-square quotient. -/
def inverseMap : R ⧸ IdentityDifferential.augmentationIdeal R ε ^ 2 →ₐ[A]
    Ring (A := A) (ι := ι) :=
  Ideal.Quotient.liftₐ _ (taylorMap ε b) (fun _ hr => taylorMap_square_zero ε b hr)

include hb in
/-- Both square quotients are equivalent, preserving all classes. -/
def quotientEquiv : Ring (A := A) (ι := ι) ≃ₐ[A]
    R ⧸ IdentityDifferential.augmentationIdeal R ε ^ 2 :=
  AlgEquiv.ofAlgHom (quotientMap ε g) (inverseMap ε b) (by
    apply Ideal.Quotient.algHom_ext
    exact quotientMap_taylorMap ε b g hb) (by
    apply Ideal.Quotient.algHom_ext
    exact taylorMap_parameterMap ε b g hb)

include hb in
/-- The constructed inverse preserves ALL literal augmentation-square classes. -/
theorem quotientEquiv_symm_mk (r : R) :
    (quotientEquiv ε b g hb).symm (Ideal.Quotient.mk _ r) = taylorMap ε b r := rfl

/-- The square-adic completion maps canonically to the variable-adic completion. -/
def squareCompletionMap : AdicCompletion (variableIdeal (A := A) (ι := ι) ^ 2)
    (Polynomial (A := A) (ι := ι)) →ₐ[A]
      AdicCompletion (variableIdeal (A := A) (ι := ι)) (Polynomial (A := A) (ι := ι)) :=
  AdicParameterComparison.completionMap _ _ (AlgHom.id A _)
    (by
      change (variableIdeal ^ 2).map (RingHom.id _) ≤ variableIdeal
      rw [Ideal.map_id]
      exact Ideal.pow_le_self (by decide : 2 ≠ 0))

omit [Fintype ι] in
/-- The square-adic first projection is the literal second projection after comparison. -/
theorem squareCompletionMap_eval_two (x : AdicCompletion (variableIdeal (A := A) (ι := ι) ^ 2)
    (Polynomial (A := A) (ι := ι))) :
    AdicCompletion.evalₐ (variableIdeal (A := A) (ι := ι)) 2 (squareCompletionMap x) =
      AdicCompletion.evalOneₐ (variableIdeal (A := A) (ι := ι) ^ 2) x := by
  induction x using AdicCompletion.induction_on with
  | h f =>
    rw [squareCompletionMap, AdicParameterComparison.completionMap_eval, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk (variableIdeal ^ 2) (f.val 2) = _
    rw [AdicCompletion.evalOneₐ, AlgHom.comp_apply, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk (variableIdeal ^ 2) (f.val 2) = Ideal.Quotient.mk _ (f.val 1)
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa [Ideal.smul_top_eq_map] using
      SModEq.sub_mem.mp (f.property (by decide : 1 ≤ 2)).symm

/-- Genuine formal smoothness lifts the explicit second-order map with ALL its linear coordinates. -/
theorem exists_secondOrderLift [Algebra.FormallySmooth A R] :
    ∃ l : R →ₐ[A] AdicCompletion (variableIdeal (A := A) (ι := ι))
        (Polynomial (A := A) (ι := ι)),
      ((AdicCompletion.evalₐ (variableIdeal (A := A) (ι := ι)) 2).restrictScalars A).comp l =
        taylorMap ε b := by
  obtain ⟨l, hl⟩ := IdentityCompletion.exists_lift (variableIdeal (A := A) (ι := ι) ^ 2)
    (taylorMap ε b)
  refine ⟨squareCompletionMap.comp l, ?_⟩
  apply AlgHom.ext
  intro r
  exact (squareCompletionMap_eval_two (l r)).trans (AlgHom.congr_fun hl r)

end LocalDensityMass.SecondOrderParameters
