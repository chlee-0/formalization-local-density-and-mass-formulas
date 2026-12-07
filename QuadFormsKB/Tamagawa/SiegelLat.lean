/-
Copyright (c) 2026 Jonathan Hanke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Hanke
-/
import QuadFormsKB.Lattices.Genus
import QuadFormsKB.Lattices.Steinitz

/-! Local free models of an integral lattice over a number field. -/

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa.SiegelLat

open NumberField IsDedekindDomain QuadFormsKB.Lattices QuadFormsKB.QuadForm

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

/-! ### Local free models -/

section Model

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- **A local free model of $L$ at $\mathfrak p$**: $A \in \mathrm{GL}_N(F)$ with $A\mathcal O_F^N \subseteq L$ and $(A\mathcal O_F^N)_\mathfrak p = L_\mathfrak p$. -/
def IsLocModel (L : Lat F N) (A : GL (Fin N) F) : Prop :=
  Lattices.latOf A ≤ L.1 ∧ loc v (Lattices.latOf A) = loc v L.1

/-- The diagonal matrix $\mathrm{diag}(1, \dots, 1, a)$. -/
def lastDiag {m : ℕ} (a : F) : Fin (m + 1) → F := fun i => if i = Fin.last m then a else 1

theorem lastDiag_ne_zero {m : ℕ} {a : F} (ha : a ≠ 0) (i : Fin (m + 1)) : lastDiag a i ≠ 0 := by
  unfold lastDiag; split_ifs <;> simp [ha]

/-- $\mathrm{diag}(1, \dots, 1, a) \in \mathrm{GL}_{m+1}(F)$. -/
def lastDiagGL {m : ℕ} {a : F} (ha : a ≠ 0) : GL (Fin (m + 1)) F :=
  Matrix.nonsingInvUnit (diagonal (lastDiag a)) (isUnit_iff_ne_zero.mpr (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => lastDiag_ne_zero ha i))

theorem lastDiagGL_val {m : ℕ} {a : F} (ha : a ≠ 0) :
    (lastDiagGL (m := m) ha).val = diagonal (lastDiag a) := rfl

/-- A nonzero finitely generated $\mathcal O_F$-submodule of $F$ has an element of maximal valuation. -/
theorem exists_max_valuation {𝔠 : Submodule (𝓞 F) F} (hfg : 𝔠.FG) (hne : 𝔠 ≠ ⊥) :
    ∃ a ∈ 𝔠, a ≠ 0 ∧ ∀ c ∈ 𝔠, v.valuation F c ≤ v.valuation F a := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hne' : (s.filter (· ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hne
    rw [← hs, Submodule.span_eq_bot]
    intro x hx; simpa using h hx
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun c => v.valuation F c) hne'
  rw [Finset.mem_filter] at ha
  refine ⟨a, hs ▸ Submodule.subset_span ha.1, ha.2, fun c hc => ?_⟩
  rw [← hs] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]; exact zero_le
    · exact hmax x (Finset.mem_filter.mpr ⟨hx, hx0⟩)
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul]
    calc v.valuation F (algebraMap (𝓞 F) F r) * v.valuation F x ≤ 1 * v.valuation F x :=
          mul_le_mul_left (v.valuation_le_one r) _
      _ = _ := one_mul _
      _ ≤ _ := hx

/-- **Every lattice has a local free model at every prime** (Steinitz's normal form, O'Meara 81:5, p. 212; locally every ideal is principal). -/
@[kb "omeara1963" "§81B, 81:5, p. 212"]
theorem exists_isLocModel {m : ℕ} (L : Lat F (m + 1)) : ∃ A, IsLocModel v L A := by
  classical
  obtain ⟨γ, 𝔠, hL⟩ := Steinitz.exists_eq_glImage_steinitzLat L.2
  set prj : (Fin (m + 1) → F) →ₗ[𝓞 F] F :=
    (LinearMap.proj (R := F) (φ := fun _ : Fin (m + 1) => F) (Fin.last m)).restrictScalars (𝓞 F)
  -- `𝔠` is the image of `γ⁻¹ L` under the last coordinate
  have hγinv : glImage γ⁻¹ L.1 = Steinitz.steinitzLat 𝔠 := by
    rw [hL, ← glImage_mul, inv_mul_cancel, glImage_one]
  have h𝔠 : 𝔠 = (Steinitz.steinitzLat (m := m) 𝔠).map prj := by
    ext c
    constructor
    · intro hc
      refine ⟨Pi.single (Fin.last m) c, ⟨fun i => ⟨0, ?_⟩, by simpa using hc⟩, by simp [prj]⟩
      simp [Fin.castSucc_ne_last]
    · rintro ⟨x, hx, rfl⟩; exact hx.2
  have hfg : 𝔠.FG := by
    rw [h𝔠, ← hγinv]
    exact (L.2.1.1.map _).map _
  -- `𝔠 ≠ 0`: otherwise `L` lies in a hyperplane
  have hne : 𝔠 ≠ ⊥ := by
    intro h0
    set f : (Fin (m + 1) → F) →ₗ[F] F :=
      (LinearMap.proj (R := F) (φ := fun _ : Fin (m + 1) => F) (Fin.last m)).comp (Matrix.mulVecLin γ⁻¹.val)
    have hsub : (L.1 : Set (Fin (m + 1) → F)) ⊆ LinearMap.ker f := by
      intro x hx
      have hx' : γ⁻¹.val *ᵥ x ∈ Steinitz.steinitzLat 𝔠 := hγinv ▸ mulVec_mem_glImage hx
      have := hx'.2
      rw [h0, Submodule.mem_bot] at this
      simpa [f] using this
    have htop := Submodule.span_le.mpr hsub
    rw [L.2.2] at htop
    have h1 := htop (Submodule.mem_top (x := γ.val *ᵥ Pi.single (Fin.last m) 1))
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Matrix.mulVecLin_apply, mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec, LinearMap.proj_apply] at h1
    simp at h1
  obtain ⟨a, ha𝔠, ha0, hmax⟩ := exists_max_valuation v hfg hne
  set D := lastDiagGL (m := m) ha0
  refine ⟨γ * D, ?_, ?_⟩
  · -- `γ D 𝓞^N ⊆ γ (𝓞^m ⊕ 𝔠)`
    rw [hL, Lattices.latOf, glImage_mul]
    refine Submodule.map_mono fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_glImage.mp hx
    obtain ⟨z, rfl⟩ := mem_intVec_iff_exists.mp hy
    refine ⟨fun i => ⟨z i.castSucc, ?_⟩, ?_⟩
    · simp [D, lastDiagGL_val, mulVec_diagonal, lastDiag, Fin.castSucc_ne_last, intCoe]
    · simp only [D, lastDiagGL_val, mulVec_diagonal, lastDiag, if_true]
      rw [show a * intCoe z (Fin.last m) = z (Fin.last m) • a by
        rw [Algebra.smul_def, mul_comm]]
      exact 𝔠.smul_mem _ ha𝔠
  · rw [Lattices.latOf, glImage_mul, hL, loc_glImage v γ, loc_glImage v γ]
    congr 1
    refine le_antisymm (loc_mono v ?_) ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_glImage.mp hx
      obtain ⟨z, rfl⟩ := mem_intVec_iff_exists.mp hy
      refine ⟨fun i => ⟨z i.castSucc, ?_⟩, ?_⟩
      · simp [D, lastDiagGL_val, mulVec_diagonal, lastDiag, Fin.castSucc_ne_last, intCoe]
      · simp only [D, lastDiagGL_val, mulVec_diagonal, lastDiag, if_true]
        rw [show a * intCoe z (Fin.last m) = z (Fin.last m) • a by
          rw [Algebra.smul_def, mul_comm]]
        exact 𝔠.smul_mem _ ha𝔠
    · rw [loc, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      -- the coefficients `x_i / d_i ∈ 𝔬`
      have hcoef : ∀ i, Valued.v (algebraMap F Fv (x i / lastDiag a i)) ≤ 1 := by
        intro i
        rw [valued_algebraMap]
        by_cases hi : i = Fin.last m
        · subst hi
          simp only [lastDiag, if_true, map_div₀]
          have hva : v.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
          rw [div_le_one₀ (zero_lt_iff.mpr hva)]
          exact hmax _ hx.2
        · simp only [lastDiag, hi, if_false, div_one]
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          obtain ⟨b, hb⟩ := hx.1 i'
          rw [← hb]; exact v.valuation_le_one b
      have hsum : locVec v x = ∑ i, toO v _ (hcoef i) • locVec v (D.val *ᵥ Pi.single i 1) := by
        funext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_apply_coe, locVec_apply, toO, D, lastDiagGL_val, mulVec_diagonal,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
        simp only [if_true]
        show _ = algebraMap F Fv (x k / lastDiag a k) * algebraMap F Fv (lastDiag a k)
        rw [← map_mul, div_mul_cancel₀ _ (lastDiag_ne_zero ha0 k)]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (locVec_mem_loc v (mulVec_mem_glImage (single_one_mem_intVec i)))

theorem IsLocModel.isIntegral {L : Lat F N} {A : GL (Fin N) F} (h : IsLocModel v L A) {Q : QuadForm F N}
    (hL : Lattices.IsIntegral Q L.1) : Lattices.IsIntegral Q (Lattices.latOf A) := fun x hx => hL x (h.1 hx)

end Model

end QuadFormsKB.Tamagawa.SiegelLat
