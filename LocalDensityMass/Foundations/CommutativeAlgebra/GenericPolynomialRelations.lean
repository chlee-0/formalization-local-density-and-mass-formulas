import LocalDensityMass.Invariants.FiniteExponentDivisibility
import LocalDensityMass.Foundations.FlatDescent.FlatClosure

/-! Finite polynomial presentations and finite support-direction relations
in the same generic tensor. Support control is not leading-term generation. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace LocalDensityMass.GenericPolynomialRelations
variable (B : Type*) [CommRing B] (R : Type*) [CommRing R] [Algebra B R]

/-- Finite type constructs coordinates and a surjective evaluation. -/
theorem presentation [Algebra.FiniteType B R] :
    ∃ s : Finset R, Function.Surjective (MvPolynomial.aeval (fun e : s => e.val) : MvPolynomial s B →ₐ[B] R) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := B) (A := R)
  refine ⟨s,(AlgHom.range_eq_top _).mp ?_⟩
  rw [← Algebra.adjoin_range_eq_range_aeval]
  simpa only [Subtype.range_coe_subtype,Finset.setOf_mem] using hs

variable [IsDomain B] (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]
variable {σ : Type*} (v : σ → R)

/-- Same generic polynomial evaluation, with full coefficient and variable values. -/
def genericEval : MvPolynomial σ F →ₐ[F] F ⊗[B] R :=
  MvPolynomial.aeval (fun e => FlatClosure.genericMap B F R (v e))

omit [IsDomain B] [IsFractionRing B F] in
theorem genericEval_variable (e : σ) : genericEval B R F v (MvPolynomial.X e) =
    (1 : F) ⊗ₜ[B] v e := MvPolynomial.aeval_X _ _

omit [IsDomain B] [IsFractionRing B F] in
theorem genericEval_scalar (a : F) : genericEval B R F v (MvPolynomial.C a) =
    algebraMap F (F ⊗[B] R) a := MvPolynomial.aeval_C _ _

omit [IsDomain B] [IsFractionRing B F] in
/-- Entire polynomial evaluation square. Every old coefficient is retained. -/
theorem base_square (p : MvPolynomial σ B) :
    genericEval B R F v (MvPolynomial.map (algebraMap B F) p) =
      FlatClosure.genericMap B F R (MvPolynomial.aeval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [genericEval]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p e hp => simp only [map_mul,MvPolynomial.map_X,hp,genericEval_variable,MvPolynomial.aeval_X]; rfl

/-- Full relation ideal of the same receiving evaluation. -/
def genericKernel : Ideal (MvPolynomial σ F) := RingHom.ker (genericEval B R F v)

omit [IsDomain B] [IsFractionRing B F] in
/-- A finite family of true generic relations controls ALL supported monomial directions. -/
theorem relation_family [Finite σ] :
    ∃ s : Finset (σ →₀ ℕ), ∃ p : s → MvPolynomial σ F,
      (∀ e : s, genericEval B R F v (p e) = 0 ∧ (p e).coeff e.val ≠ 0) ∧
      ∀ q, genericEval B R F v q = 0 → ∀ d, q.coeff d ≠ 0 → ∃ e : s, e.val ≤ d :=
  RelationCoefficientSupport.witnesses (genericKernel B R F v)

/-- ONE nonzero base scalar clears ALL coefficients of every selected whole relation. -/
theorem cleared_relation_family [Finite σ] :
    ∃ s : Finset (σ →₀ ℕ), ∃ p : s → MvPolynomial σ F, ∃ a : B, a ≠ 0 ∧
      (∀ e : s, genericEval B R F v (p e) = 0 ∧ (p e).coeff e.val ≠ 0) ∧
      (∀ e : s, ∀ d, ∃ r : B, algebraMap B F r = a • (p e).coeff d) ∧
      ∀ q, genericEval B R F v q = 0 → ∀ d, q.coeff d ≠ 0 → ∃ e : s, e.val ≤ d := by
  classical
  obtain ⟨s,p,hp,hcover⟩ := relation_family B R F v
  let c : Finset F := s.attach.biUnion (fun e => (p e).support.image (fun d => (p e).coeff d))
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finset B⁰ c
  refine ⟨s,p,a.val,nonZeroDivisors.ne_zero a.property,hp,?_,hcover⟩
  intro e d
  by_cases hd : d ∈ (p e).support
  · apply ha
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_attach _ e,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
  · have hz : (p e).coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff,not_ne_iff] using hd
    exact ⟨0,by simp [hz]⟩
/-- Full transparent statement for the polynomial presentation and finite support relations. -/
def HasClearedRelations : Prop :=
  ∃ g : Finset R,
    Function.Surjective (MvPolynomial.aeval (fun e : g => e.val) : MvPolynomial g B →ₐ[B] R) ∧
    (∀ q : MvPolynomial g B,
      genericEval B R F (fun e : g => e.val) (MvPolynomial.map (algebraMap B F) q) =
        FlatClosure.genericMap B F R (MvPolynomial.aeval (fun e : g => e.val) q)) ∧
    ∃ s : Finset (g →₀ ℕ), ∃ p : s → MvPolynomial g F, ∃ a : B, a ≠ 0 ∧
      (∀ e : s, genericEval B R F (fun e : g => e.val) (p e) = 0 ∧ (p e).coeff e.val ≠ 0) ∧
      (∀ e : s, ∀ d, ∃ r : B, algebraMap B F r = a • (p e).coeff d) ∧
      ∀ q, genericEval B R F (fun e : g => e.val) q = 0 → ∀ d,
        q.coeff d ≠ 0 → ∃ e : s, e.val ≤ d

/-- Finite type constructs ALL coordinates, directions and ONE whole-coefficient denominator. -/
theorem own_cleared_presentation [Algebra.FiniteType B R] : HasClearedRelations B R F := by
  obtain ⟨g,hg⟩ := presentation B R
  exact ⟨g,hg,base_square B R F (fun e : g => e.val),
    cleared_relation_family B R F (fun e : g => e.val)⟩
end LocalDensityMass.GenericPolynomialRelations
