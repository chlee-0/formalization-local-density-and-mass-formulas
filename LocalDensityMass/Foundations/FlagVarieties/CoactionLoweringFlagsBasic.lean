import LocalDensityMass.Foundations.HopfAlgebras.CoactionStableQuotientBasic

/-! Finite lowering flags over the base field, with whole coaction
identity on each exact successive quotient. No field descent is hidden. -/
noncomputable section
open TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)

/-- Strict base-field enlargement with the entire quotient coaction
identity, before evaluating at ANY point. -/
def loweringStep (S W : Submodule k V) : Prop :=
  S < W ∧ ∀ x ∈ W, TensorProduct.map S.mkQ LinearMap.id (defect δ x) = 0

/-- Whole coaction lowering implies coaction stability of the new space. -/
theorem loweringStep_stable {S W : Submodule k V} (h : loweringStep δ S W) : Stable δ W := by
  let q : V ⧸ S →ₗ[k] V ⧸ W := S.mapQ W LinearMap.id h.1.le
  have he : TensorProduct.map W.mkQ (LinearMap.id : R →ₗ[k] R) =
      (TensorProduct.map q LinearMap.id).comp (TensorProduct.map S.mkQ LinearMap.id) := by
    ext v r
    rfl
  intro x hx
  change TensorProduct.map W.mkQ LinearMap.id (δ x) = 0
  have hz := h.2 x hx
  have hh : TensorProduct.map W.mkQ LinearMap.id (defect δ x) = 0 := by
    rw [he,LinearMap.comp_apply,hz,map_zero]
  have hx0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
  change TensorProduct.map W.mkQ LinearMap.id (δ x-x ⊗ₜ[k] (1 : R)) = 0 at hh
  simpa only [map_sub,TensorProduct.map_tmul,hx0,TensorProduct.zero_tmul,sub_zero] using hh

/-- A lifted whole quotient invariant strictly enlarges S; ALL vectors of
the enlargement retain their exact full coaction equation modulo S. -/
theorem enlarge (S : Submodule k V) (hS : Stable δ S) (v : V) (hv : v ∉ S)
    (hδ : TensorProduct.map S.mkQ LinearMap.id (defect δ v) = 0) :
    ∃ W, loweringStep δ S W := by
  let W := S ⊔ Submodule.span k {v}
  let J := LinearMap.ker ((TensorProduct.map S.mkQ LinearMap.id).comp (defect δ))
  have hSJ : S ≤ J := by
    intro x hx
    have hh : TensorProduct.map S.mkQ LinearMap.id (δ x) = 0 := hS hx
    have hx0 : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    change TensorProduct.map S.mkQ LinearMap.id (δ x-x ⊗ₜ[k] (1 : R)) = 0
    rw [map_sub,hh,TensorProduct.map_tmul,hx0,TensorProduct.zero_tmul,sub_self]
  have hWJ : W ≤ J := sup_le hSJ ((Submodule.span_singleton_le_iff_mem v J).mpr hδ)
  have hvW : v ∈ W := (show Submodule.span k {v} ≤ W from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton v))
  refine ⟨W,lt_of_le_of_ne le_sup_left (fun he => hv (he ▸ hvW)),?_⟩
  intro x hx
  exact hWJ hx

/-- Finite LIST of base-field subspaces, from S to top. -/
def hasLoweringFlag (S : Submodule k V) : Prop :=
  ∃ s : List (Submodule k V), s.IsChain (loweringStep δ) ∧
    s.head? = some S ∧ s.getLast? = some ⊤

/-- Noetherian induction constructs the whole-coaction flag, retaining zero
spaces and without a flag/stability/triangularization certificate. -/
theorem flag_of_steps [Module.Finite k V]
    (hstep : ∀ S : Submodule k V, Stable δ S → S ≠ ⊤ → ∃ W, loweringStep δ S W)
    (S : Submodule k V) (hS : Stable δ S) : hasLoweringFlag δ S := by
  classical
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    by_cases ht : S = ⊤
    · subst S
      exact ⟨[⊤],List.isChain_singleton _,rfl,rfl⟩
    · obtain ⟨W,hW⟩ := hstep S hS ht
      obtain ⟨s,hs,hh,hl⟩ := ih W hW.1 (loweringStep_stable δ hW)
      cases s with
      | nil => simp at hh
      | cons U tail =>
        have he : U = W := Option.some.inj hh
        subst U
        exact ⟨S::W::tail,List.IsChain.cons_cons hW hs,rfl,
          List.getLast?_cons_cons.trans hl⟩
end LocalDensityMass.CoactionInvariants
