import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Defs

/-! Entire augmentation fibre ideals and their finite selection in a noetherian
receiving ring. No flatness, quotient or stabilization certificate is assumed. -/
noncomputable section
namespace LocalDensityMass.AugmentationFibre
universe u
variable {k B R : Type u} [CommRing k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R]

/-- The entire unit-fibre ideal in the receiving coordinates. -/
def ideal (θ : B →ₐ[k] R) (ε : B →ₐ[k] k) : Ideal R :=
  Ideal.map θ.toRingHom (RingHom.ker ε.toRingHom)

/-- Killing the full ideal is precisely the whole counit factor equation. -/
theorem factor_iff (θ : B →ₐ[k] R) (ε : B →ₐ[k] k)
    {T : Type u} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T) :
    ideal θ ε ≤ RingHom.ker φ.toRingHom ↔
      φ.comp θ = (Algebra.ofId k T).comp ε := by
  rw [ideal, Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    apply AlgHom.ext
    intro b
    change φ (θ b) = algebraMap k T (ε b)
    have hb : b - algebraMap k B (ε b) ∈ RingHom.ker ε.toRingHom := by
      change ε (b - algebraMap k B (ε b)) = 0
      simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hz : φ (θ (b - algebraMap k B (ε b))) = 0 := h hb
    simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using hz
  · intro h b hb
    change φ (θ b) = 0
    change ε b = 0 at hb
    have hv := AlgHom.congr_fun h b
    change φ (θ b) = algebraMap k T (ε b) at hv
    simpa only [hb, map_zero] using hv

/-- The quotient has unique factors over every receiving algebra. -/
theorem unique_factor (θ : B →ₐ[k] R) (ε : B →ₐ[k] k)
    {T : Type u} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T)
    (hf : φ.comp θ = (Algebra.ofId k T).comp ε) :
    ∃! ψ : R ⧸ ideal θ ε →ₐ[k] T,
      ψ.comp (Ideal.Quotient.mkₐ k (ideal θ ε)) = φ := by
  refine ⟨Ideal.Quotient.liftₐ _ φ ((factor_iff θ ε φ).mpr hf), ?_, ?_⟩
  · ext r
    rfl
  · intro ψ hψ
    apply AlgHom.ext
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AlgHom.congr_fun hψ r

/-- Every subalgebra with the restricted counit gives a smaller entire fibre ideal. -/
theorem subalgebra_le (θ : B →ₐ[k] R) (ε : B →ₐ[k] k) (C : Subalgebra k B) :
    ideal (θ.comp C.val) (ε.comp C.val) ≤ ideal θ ε := by
  rw [ideal, Ideal.map_le_iff_le_comap]
  intro c hc
  exact Ideal.mem_map_of_mem θ.toRingHom hc

/-- Noetherianity selects finitely many augmentation coefficients. Every
subalgebra containing them has the same entire fibre ideal. -/
theorem finite_selection (θ : B →ₐ[k] R) (ε : B →ₐ[k] k) [IsNoetherianRing R] :
    ∃ s : Finset B, (∀ b ∈ s, ε b = 0) ∧
      ∀ C : Subalgebra k B, (∀ b ∈ s, b ∈ C) →
        ideal (θ.comp C.val) (ε.comp C.val) = ideal θ ε := by
  classical
  let E : Set R := θ '' (RingHom.ker ε.toRingHom : Set B)
  have he : ideal θ ε = Ideal.span E := by
    rw [ideal, ← Ideal.span_eq (RingHom.ker ε.toRingHom), Ideal.map_span]
    rfl
  have hfg : (Submodule.span R E).FG := by
    exact IsNoetherian.noetherian _
  obtain ⟨t,ht,het⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hfg
  have hw : ∀ r : t, ∃ b : B, ε b = 0 ∧ θ b = r.val := by
    intro r
    obtain ⟨b,hb,hbr⟩ := ht r.property
    exact ⟨b,hb,hbr⟩
  choose b hb hbr using hw
  refine ⟨t.attach.image b, ?_, ?_⟩
  · intro x hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    exact hb r
  · intro C hC
    apply le_antisymm (subalgebra_le θ ε C)
    rw [he, show Ideal.span E = Ideal.span (t : Set R) from het]
    rw [Ideal.span_le]
    intro r hr
    let c : C := ⟨b ⟨r,hr⟩, hC _ (Finset.mem_image.mpr ⟨⟨r,hr⟩, Finset.mem_attach _ _, rfl⟩)⟩
    have hc : c ∈ RingHom.ker (ε.comp C.val).toRingHom := hb ⟨r,hr⟩
    have hm := Ideal.mem_map_of_mem (θ.comp C.val).toRingHom hc
    change θ (b ⟨r,hr⟩) ∈ ideal (θ.comp C.val) (ε.comp C.val) at hm
    rwa [hbr ⟨r,hr⟩] at hm
end LocalDensityMass.AugmentationFibre
