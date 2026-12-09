import LocalDensityMass.Geometry.Smoothening.NilpotentCotangentAutomorphism
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Compatible quotient endomorphisms with identity square quotient are
automorphisms at every power, including zero. -/
noncomputable section
namespace LocalDensityMass.AdicQuotientAutomorphism
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable (I : Ideal R) (f : (m : ℕ) → R ⧸ I ^ m →ₐ[A] R ⧸ I ^ m)
  (hf : ∀ {m n} (h : m ≤ n),
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (f n) =
      (f m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)))
  (h2 : f 2 = AlgHom.id A _)

include hf h2 in
/-- The entire compatible endomorphism family is bijective, without finite-length hypotheses. -/
theorem bijective (m : ℕ) : Function.Bijective (f m) := by
  by_cases hm : m ≤ 2
  · have he : f m = AlgHom.id A _ := by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hm) x
      have h := AlgHom.congr_fun (hf hm) y
      rw [h2] at h
      exact h.symm
    rw [he]
    exact Function.bijective_id
  · have hm' : 2 ≤ m := by omega
    let K : Ideal (R ⧸ I ^ m) := I.map (Ideal.Quotient.mk (I ^ m))
    have hnil : K ^ m = ⊥ := by
      change (I.map (Ideal.Quotient.mk (I ^ m))) ^ m = ⊥
      rw [← Ideal.map_pow, Ideal.map_quotient_self]
    apply NilpotentCotangentAutomorphism.bijective K (f m) ?_ hnil
    intro x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f m x - x)
    have hfactor : Ideal.Quotient.factor (Ideal.pow_le_pow_right hm') (f m x - x) = 0 := by
      rw [map_sub]
      have h := AlgHom.congr_fun (hf hm') x
      rw [h2] at h
      exact sub_eq_zero.mpr h
    rw [← hr, Ideal.Quotient.factor_mk] at hfactor
    have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk (I ^ m))
      (Ideal.Quotient.eq_zero_iff_mem.mp hfactor)
    rw [Ideal.map_pow] at hmem
    exact hr ▸ hmem

end LocalDensityMass.AdicQuotientAutomorphism

namespace LocalDensityMass.AdicQuotientComparison
universe u
variable {A P E : Type u} [CommRing A] [CommRing P] [CommRing E]
  [Algebra A P] [Algebra A E]
variable (J : Ideal P) (I : Ideal E)
  (q : (m : ℕ) → P ⧸ J ^ m →ₐ[A] E ⧸ I ^ m)
  (r : (m : ℕ) → E ⧸ I ^ m →ₐ[A] P ⧸ J ^ m)
  (hq : ∀ {m n} (h : m ≤ n),
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (q n) =
      (q m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)))
  (hr : ∀ {m n} (h : m ≤ n),
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (r n) =
      (r m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)))
  (hqr : (q 2).comp (r 2) = AlgHom.id A _)
  (hrq : (r 2).comp (q 2) = AlgHom.id A _)

include hq hr hqr hrq in
/-- Compatible quotient comparisons are bijective at all powers. -/
theorem bijective (m : ℕ) : Function.Bijective (q m) ∧ Function.Bijective (r m) := by
  have hcq : Function.Bijective ((q m).comp (r m)) := by
    apply AdicQuotientAutomorphism.bijective I (fun n => (q n).comp (r n)) ?_ hqr m
    intro i j h
    apply AlgHom.ext
    intro x
    have h1 := AlgHom.congr_fun (hq h) (r j x)
    have h2 := AlgHom.congr_fun (hr h) x
    exact h1.trans (congrArg (q i) h2)
  have hcr : Function.Bijective ((r m).comp (q m)) := by
    apply AdicQuotientAutomorphism.bijective J (fun n => (r n).comp (q n)) ?_ hrq m
    intro i j h
    apply AlgHom.ext
    intro x
    have h1 := AlgHom.congr_fun (hr h) (q j x)
    have h2 := AlgHom.congr_fun (hq h) x
    exact h1.trans (congrArg (r i) h2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y h
    exact hcr.injective (congrArg (r m) h)
  · intro x
    obtain ⟨y, hy⟩ := hcq.surjective x
    exact ⟨r m y, hy⟩
  · intro x y h
    exact hcq.injective (congrArg (q m) h)
  · intro x
    obtain ⟨y, hy⟩ := hcr.surjective x
    exact ⟨q m y, hy⟩

end LocalDensityMass.AdicQuotientComparison
