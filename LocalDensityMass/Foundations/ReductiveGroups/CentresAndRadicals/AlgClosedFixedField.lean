import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.Galois.Basic

/-! For algebraically closed fields `k0 → K` (any characteristic, `K/k0` possibly
transcendental, `K = k0` allowed), an element of `K` fixed by every
`k0`-algebra automorphism of `K` lies in the image of `algebraMap k0 K`.
Proof: a non-constant `x` is transcendental; extend `{x}` to a transcendence
basis `t`; the polynomial automorphism `X_x ↦ X_x + 1` of `k0[t]` extends to
the algebraic closure `K` of `k0[t]`, and moves `x`. -/

noncomputable section
open scoped Polynomial
namespace LocalDensityMass.Foundations.ReductiveGroups.AlgClosedFixedField

section Shift
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (i0 : ι)

/-- The polynomial substitution `X i0 ↦ X i0 + c`, other variables fixed. -/
def shiftHom (c : R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  MvPolynomial.aeval fun i => if i = i0 then MvPolynomial.X i + MvPolynomial.C c
    else MvPolynomial.X i

theorem shiftHom_X (c : R) (i : ι) :
    shiftHom i0 c (MvPolynomial.X i) =
      if i = i0 then MvPolynomial.X i + MvPolynomial.C c else MvPolynomial.X i := by
  simp [shiftHom]

theorem shiftHom_comp (c d : R) :
    (shiftHom i0 c).comp (shiftHom i0 d) = shiftHom i0 (c + d) := by
  ext i
  by_cases h : i = i0
  · subst h; simp [shiftHom_X, add_assoc]
  · simp [shiftHom_X, h]

theorem shiftHom_zero : shiftHom (R := R) i0 0 = AlgHom.id R _ := by
  ext i; by_cases h : i = i0 <;> simp [shiftHom_X, h]

/-- The shift as an algebra automorphism. -/
def shiftEquiv (c : R) : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  AlgEquiv.ofAlgHom (shiftHom i0 c) (shiftHom i0 (-c))
    (by rw [shiftHom_comp, add_neg_cancel, shiftHom_zero])
    (by rw [shiftHom_comp, neg_add_cancel, shiftHom_zero])

theorem shiftEquiv_X_self (c : R) :
    shiftEquiv i0 c (MvPolynomial.X i0) = MvPolynomial.X i0 + MvPolynomial.C c := by
  simp [shiftEquiv, shiftHom_X]
end Shift

variable {k0 : Type*} {K : Type*} [Field k0] [Field K] [Algebra k0 K]

/-- For a transcendence basis `v` of an algebraically closed `K`, every
automorphism of the polynomial algebra extends to a `k0`-automorphism of `K`
compatible with `aeval v`. -/
theorem exists_algEquiv_extending [IsAlgClosed K] {ι : Type*} {w : ι → K}
    (hw : IsTranscendenceBasis k0 w) (φ : MvPolynomial ι k0 ≃ₐ[k0] MvPolynomial ι k0) :
    ∃ σ : K ≃ₐ[k0] K, ∀ p, σ (MvPolynomial.aeval w p) = MvPolynomial.aeval w (φ p) := by
  -- same proof as Mathlib `IsAlgClosed.isAlgClosure_of_transcendence_basis`
  have : IsAlgClosure (Algebra.adjoin k0 (Set.range w)) K :=
    { isAlgClosed := inferInstance, isAlgebraic := hw.isAlgebraic }
  let A := Algebra.adjoin k0 (Set.range w)
  let ψ : A ≃ₐ[k0] A := (hw.1.aevalEquiv.symm.trans φ).trans hw.1.aevalEquiv
  let τ : K ≃+* K := IsAlgClosure.equivOfEquiv K K ψ.toRingEquiv
  have hτ : ∀ a : A, τ (algebraMap A K a) = algebraMap A K (ψ a) := fun a =>
    IsAlgClosure.equivOfEquiv_algebraMap K K ψ.toRingEquiv a
  refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun c => ?_, fun p => ?_⟩
  · have h1 : algebraMap k0 K c = algebraMap A K (algebraMap k0 A c) := rfl
    rw [h1, hτ, AlgEquiv.commutes]
  · change τ (MvPolynomial.aeval w p) = _
    rw [← hw.1.algebraMap_aevalEquiv, hτ, ← hw.1.algebraMap_aevalEquiv]
    congr 1
    simp [ψ]

/-- Membership in `k0` is exactly invariance under all `k0`-automorphisms. -/
theorem fixed_iff_mem_range [IsAlgClosed k0] [IsAlgClosed K] (x : K) :
    (∀ σ : K ≃ₐ[k0] K, σ x = x) ↔ x ∈ Set.range (algebraMap k0 K) := by
  classical
  constructor
  · intro hfix
    by_contra hx
    have htr : Transcendental k0 x := by
      intro halg
      have hint : IsIntegral k0 x := halg.isIntegral
      have := IntermediateField.adjoin.finiteDimensional hint
      have : Algebra.IsIntegral k0 (IntermediateField.adjoin k0 ({x} : Set K)) :=
        Algebra.IsIntegral.of_finite k0 _
      obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
        (k := k0) (K := IntermediateField.adjoin k0 ({x} : Set K))).2
          ⟨x, IntermediateField.mem_adjoin_simple_self k0 x⟩
      exact hx ⟨c, congrArg Subtype.val hc⟩
    have hind : AlgebraicIndepOn k0 id ({x} : Set K) := by
      change AlgebraicIndependent k0 (fun i : ({x} : Set K) => (i : K))
      exact (algebraicIndependent_unique_type_iff (ι := ({x} : Set K))).2 htr
    obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
    let i0 : t := ⟨x, hxt rfl⟩
    obtain ⟨σ, hσ⟩ := exists_algEquiv_extending ht (shiftEquiv i0 (1 : k0))
    have h := hσ (MvPolynomial.X i0)
    rw [shiftEquiv_X_self] at h
    simp only [MvPolynomial.aeval_X, map_add, map_one] at h
    have h2 : (i0 : K) = x := rfl
    rw [h2, hfix σ] at h
    exact one_ne_zero (add_eq_left.mp h.symm)
  · rintro ⟨c, rfl⟩ σ
    exact σ.commutes c

/-- Fixed-field form. -/
theorem fixedField_top_eq_bot [IsAlgClosed k0] [IsAlgClosed K] :
    IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[k0] K)) = ⊥ := by
  ext x
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_bot]
  simpa using fixed_iff_mem_range (k0 := k0) x

end LocalDensityMass.Foundations.ReductiveGroups.AlgClosedFixedField
