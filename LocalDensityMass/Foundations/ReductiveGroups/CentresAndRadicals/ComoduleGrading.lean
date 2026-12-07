import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.GradedFixedLocusSmooth
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.DirectSum.Module

/-! # Coactions of a diagonalizable group as gradings

An action of the diagonalizable group `D(X) = Spec R[X]` on `Spec H` is an `R`-algebra map
`ρ : H →ₐ[R] H[X]` (here `H[X] = MonoidAlgebra H X`, which is `H ⊗[R] R[X]`) satisfying the
counit law `∑_χ ρ(h)_χ = h` and the coassociativity law `ρ(ρ(h)_χ) = single χ (ρ(h)_χ)`.

* The weight spaces `{h | ρ h = single χ h}` form an internal direct sum and a `GradedAlgebra`
 over `Additive X`. Multiplicativity of weights comes from `ρ` being an algebra map.
* The fixed locus is cut out by the ideal spanned by the coefficients `ρ(h)_χ` with `χ ≠ 1`.
 It equals the nontrivial-weight ideal of the grading.
* Points: for every `R`-algebra `A` (reduced or not), an algebra map `g : H → A` kills this
 ideal exactly when `g` is a fixed point: `map g (ρ h) = single 1 (g h)` for all `h`.
* The quotient is formally smooth when `H` is (fixed-locus step, via the graded lemma).

No condition on `R`, `X` or the characteristic is imposed beyond `X` a commutative group.
-/

open DirectSum MonoidAlgebra

namespace LocalDensityMass.Foundations.ReductiveGroups

variable {R H X : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommGroup X] [DecidableEq X]

/-- An `R[X]`-comodule algebra structure on `H`, in coefficient form. -/
structure IsGroupAlgebraCoaction (ρ : H →ₐ[R] MonoidAlgebra H X) : Prop where
  counit : ∀ h, (ρ h).coeff.sum (fun _ c => c) = h
  coassoc : ∀ h χ, ρ ((ρ h).coeff χ) = single χ ((ρ h).coeff χ)

variable (ρ : H →ₐ[R] MonoidAlgebra H X)

/-- The `χ`-weight space of the coaction. -/
def weightSpace (χ : X) : Submodule R H where
  carrier := {h | ρ h = single χ h}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, single_add]
  zero_mem' := by simp [single_zero]
  smul_mem' r h hh := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hh, smul_single]

omit [DecidableEq X] in
theorem mem_weightSpace {χ : X} {h : H} : h ∈ weightSpace ρ χ ↔ ρ h = single χ h := Iff.rfl

/-- The weight spaces indexed additively, as needed by `GradedAlgebra`. -/
def weightGrading : Additive X → Submodule R H := fun a => weightSpace ρ a.toMul

/-- The coefficient ideal: spanned by all coefficients of nontrivial weight. -/
def coefficientIdeal : Ideal H :=
  Ideal.span {y | ∃ h : H, ∃ χ : X, χ ≠ 1 ∧ y = (ρ h).coeff χ}

/-- The `χ`-coefficient as an `R`-linear map. -/
def coeffMap (χ : X) : H →ₗ[R] H where
  toFun h := (ρ h).coeff χ
  map_add' a b := by simp [coeff_add]
  map_smul' r a := by simp [coeff_smul]

theorem coeff_eq_of_mem {χ ψ : X} {h : H} (hh : h ∈ weightSpace ρ χ) :
    (ρ h).coeff ψ = if χ = ψ then h else 0 := by
  rw [(mem_weightSpace ρ).mp hh, coeff_single, Finsupp.single_apply]

variable {ρ}

omit [DecidableEq X] in
theorem IsGroupAlgebraCoaction.coeff_mem (hρ : IsGroupAlgebraCoaction ρ) (h : H) (χ : X) :
    (ρ h).coeff χ ∈ weightSpace ρ χ := hρ.coassoc h χ

omit [DecidableEq X] in
theorem IsGroupAlgebraCoaction.iSup_eq_top (hρ : IsGroupAlgebraCoaction ρ) :
    ⨆ a, weightGrading ρ a = ⊤ := by
  refine eq_top_iff.mpr fun h _ => ?_
  rw [← hρ.counit h, Finsupp.sum]
  refine Submodule.sum_mem _ fun χ _ => ?_
  exact Submodule.mem_iSup_of_mem (Additive.ofMul χ) (hρ.coeff_mem h χ)

theorem iSupIndep_weightGrading : iSupIndep (weightGrading ρ) := by
  rw [iSupIndep_def]
  intro a
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ b, ⨆ (_ : b ≠ a), weightGrading ρ b) ≤ LinearMap.ker (coeffMap ρ a.toMul) := by
    refine iSup_le fun b => iSup_le fun hb => ?_
    intro y hy
    rw [LinearMap.mem_ker]
    change (ρ y).coeff a.toMul = 0
    rw [coeff_eq_of_mem ρ hy]
    exact ite_eq_right fun hba => hb (Additive.toMul.injective hba)
  have h0 : (ρ x).coeff a.toMul = 0 := hle hx'
  simpa only [coeff_eq_of_mem ρ hx, ↓reduceIte] using h0

theorem IsGroupAlgebraCoaction.isInternal (hρ : IsGroupAlgebraCoaction ρ) :
    DirectSum.IsInternal (weightGrading ρ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_weightGrading
    hρ.iSup_eq_top

/-- The grading of `H` by the characters of `D(X)`. Weights multiply because `ρ` is an algebra
map. -/
@[instance_reducible]
noncomputable def IsGroupAlgebraCoaction.gradedAlgebra (hρ : IsGroupAlgebraCoaction ρ) :
    GradedAlgebra (weightGrading ρ) where
  __ := hρ.isInternal.chooseDecomposition
  one_mem := by
    change ρ 1 = single (Additive.toMul 0) 1
    rw [map_one, toMul_zero, MonoidAlgebra.one_def]
  mul_mem := by
    intro i j a b ha hb
    change ρ (a * b) = single (Additive.toMul (i + j)) (a * b)
    rw [map_mul, (mem_weightSpace ρ).mp ha, (mem_weightSpace ρ).mp hb, single_mul_single,
      toMul_add]

theorem IsGroupAlgebraCoaction.sub_coeff_one_mem (hρ : IsGroupAlgebraCoaction ρ) (h : H) :
    h - (ρ h).coeff 1 ∈ coefficientIdeal ρ := by
  have key : (ρ h).coeff.sum (fun _ c => c) - (ρ h).coeff 1 ∈ coefficientIdeal ρ := by
    rw [Finsupp.sum]
    by_cases h1 : (1 : X) ∈ (ρ h).coeff.support
    · rw [← Finset.add_sum_erase _ _ h1, add_sub_cancel_left]
      exact Ideal.sum_mem _ fun χ hχ =>
        Ideal.subset_span ⟨h, χ, Finset.ne_of_mem_erase hχ, rfl⟩
    · rw [Finsupp.notMem_support_iff.mp h1, sub_zero]
      exact Ideal.sum_mem _ fun χ hχ =>
        Ideal.subset_span ⟨h, χ, fun e => h1 (e ▸ hχ), rfl⟩
  rwa [hρ.counit h] at key

/-- The coefficient ideal is the nontrivial-weight ideal of the grading. -/
theorem IsGroupAlgebraCoaction.coefficientIdeal_eq (hρ : IsGroupAlgebraCoaction ρ) :
    letI := hρ.gradedAlgebra
    coefficientIdeal ρ = nontrivialWeightIdeal (weightGrading ρ) := by
  let := hρ.gradedAlgebra
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨h, χ, hχ, rfl⟩
    refine mem_nontrivialWeightIdeal (i := Additive.ofMul χ) ?_ (hρ.coeff_mem h χ)
    intro e
    exact hχ (Additive.ofMul.injective (e.trans ofMul_one.symm))
  · refine Ideal.span_le.mpr ?_
    intro a ha
    obtain ⟨i, hi, ha⟩ := Set.mem_iUnion₂.mp ha
    refine Ideal.subset_span ⟨a, i.toMul, fun e => hi ?_, ?_⟩
    · rw [← ofMul_toMul i, e, ofMul_one]
    · simp only [coeff_eq_of_mem ρ ha, ↓reduceIte]

/-- **Points of the fixed locus**, over an arbitrary (possibly nonreduced) `R`-algebra `A`. -/
theorem IsGroupAlgebraCoaction.coefficientIdeal_le_ker_iff (hρ : IsGroupAlgebraCoaction ρ)
    {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    coefficientIdeal ρ ≤ RingHom.ker g ↔ ∀ h, mapAlgHom X g (ρ h) = single 1 (g h) := by
  constructor
  · intro hle h
    apply coeff_injective
    ext ψ
    rw [coeff_mapAlgHom, coeff_single, Finsupp.single_apply]
    split_ifs with hψ
    · subst hψ
      have := hle (hρ.sub_coeff_one_mem h)
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
      exact this.symm
    · exact hle (Ideal.subset_span ⟨h, ψ, fun e => hψ e.symm, rfl⟩)
  · intro hfix
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨h, χ, hχ, rfl⟩
    have := congr(($(hfix h)).coeff χ)
    rw [coeff_mapAlgHom, coeff_single, Finsupp.single_apply, ite_eq_right (fun e => hχ e.symm)] at this
    exact this

/-- **Fixed-locus smoothness for a coaction.** -/
theorem IsGroupAlgebraCoaction.formallySmooth_quotient (hρ : IsGroupAlgebraCoaction ρ)
    [Algebra.FormallySmooth R H] : Algebra.FormallySmooth R (H ⧸ coefficientIdeal ρ) := by
  let := hρ.gradedAlgebra
  rw [hρ.coefficientIdeal_eq]
  exact formallySmooth_quotient_nontrivialWeightIdeal _

theorem IsGroupAlgebraCoaction.smooth_quotient_of_fg (hρ : IsGroupAlgebraCoaction ρ)
    [Algebra.Smooth R H] (hI : (coefficientIdeal ρ).FG) :
    Algebra.Smooth R (H ⧸ coefficientIdeal ρ) :=
  ⟨hρ.formallySmooth_quotient, Algebra.FinitePresentation.quotient hI⟩

end LocalDensityMass.Foundations.ReductiveGroups
