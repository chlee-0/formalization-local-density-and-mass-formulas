import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagStabilizer
import LocalDensityMass.Foundations.Unipotence.TriangularPointSolvability
import LocalDensityMass.Foundations.HopfAlgebras.CoactionTriangularMatrices
import LocalDensityMass.Foundations.FlagVarieties.CommutativeRepresentationFlag

/-! Bases adapted to ANY complete flag of the carrier.
Whole scalar subspace preservation gives triangular, not unitriangular,
equations. No flag variety or scheme solvability certificate is introduced. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.CompleteFlagBasis
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The ordered one-dimensional steps of a complete flag. -/
def step (S W : Submodule k V) : Prop :=
  S ≤ W ∧ finrank k W = finrank k S + 1

theorem step_strict {S W : Submodule k V} (h : step S W) : S < W := by
  apply lt_of_le_of_ne h.1
  intro he
  have hd := h.2
  rw [he] at hd
  omega

/-- The existing whole character flags have the same rank-one steps. -/
theorem chain_of_character {R : Type u} [CommRing R] [Algebra k R]
    (δ : V →ₗ[k] V ⊗[k] R) (s : List (Submodule k V))
    (hs : s.IsChain (CoactionInvariants.characterStep δ)) : s.IsChain step :=
  hs.imp (fun _ _ h => ⟨h.1.le,h.2.1⟩)

/-- Earlier prefix spans are unchanged by a basis extension. -/
theorem prefix_extend {S W : Submodule k V} {n m : ℕ}
    (b : Basis (Fin n) k S) (c : Basis (Fin (n+m)) k W)
    (hc : ∀ i : Fin n, (c (i.castAdd m)).val = (b i).val)
    {j : ℕ} (hj : j ≤ n) :
    LoweringBasis.initialSpan c j = LoweringBasis.initialSpan b j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    let t : Fin n := ⟨i.val,lt_of_lt_of_le hi hj⟩
    have he : i = t.castAdd m := Fin.ext rfl
    rw [he,hc]
    exact Submodule.subset_span ⟨t,hi,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    apply Submodule.subset_span
    exact ⟨i.castAdd m,hi,hc i⟩

theorem prefix_full {S : Submodule k V} {n : ℕ} (b : Basis (Fin n) k S) :
    LoweringBasis.initialSpan b n = S :=
  LoweringBasis.initialSpan_eq b b (m := 0) (fun _ => rfl)

variable [Module.Finite k V]

/-- Extend the same basis across one rank-one step. Every inclusive
prefix remains one of the same flag subspaces. -/
theorem extend {S W : Submodule k V} {n : ℕ}
    (flags : List (Submodule k V)) (b : Basis (Fin n) k S)
    (hb : ∀ j : Fin n, LoweringBasis.initialSpan b (j.val+1) ∈ flags)
    (hSW : step S W) (hW : W ∈ flags) :
    ∃ m : ℕ, ∃ c : Basis (Fin (n+m)) k W,
      ∀ j : Fin (n+m), LoweringBasis.initialSpan c (j.val+1) ∈ flags := by
  obtain ⟨m,c,hc⟩ := LoweringBasis.extend_basis hSW.1 b
  have hn : finrank k S = n := by simpa using finrank_eq_card_basis b
  have hnm : finrank k W = n+m := by simpa using finrank_eq_card_basis c
  have hm : m = 1 := by have h := hSW.2; omega
  refine ⟨m,c,?_⟩
  intro j
  by_cases hj : j.val < n
  · rw [prefix_extend b c hc (by omega)]
    exact hb ⟨j.val,hj⟩
  · have he : j.val+1 = n+m := by have h := j.isLt; omega
    rw [he,prefix_full]
    exact hW

/-- Follow the list, retaining earlier prefixes in that same list. -/
theorem along_list (flags s : List (Submodule k V))
    (hs : s.IsChain step) (hmem : ∀ W ∈ s, W ∈ flags)
    (S : Submodule k V) (hhead : s.head? = some S) (hlast : s.getLast? = some ⊤)
    {n : ℕ} (b : Basis (Fin n) k S)
    (hb : ∀ j : Fin n, LoweringBasis.initialSpan b (j.val+1) ∈ flags) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (⊤ : Submodule k V),
      ∀ j : Fin N, LoweringBasis.initialSpan c (j.val+1) ∈ flags := by
  induction s generalizing S n with
  | nil => simp at hhead
  | cons A tail ih =>
    have he : A = S := Option.some.inj hhead
    subst A
    cases tail with
    | nil =>
      have ht : S = ⊤ := Option.some.inj hlast
      subst S
      exact ⟨n,b,hb⟩
    | cons W tail =>
      have hh := List.isChain_cons_cons.mp hs
      obtain ⟨m,c,hc⟩ := extend flags b hb hh.1 (hmem W (by simp))
      exact ih hh.2 (fun U hU => hmem U (List.mem_cons_of_mem _ hU)) W rfl
        (List.getLast?_cons_cons.symm.trans hlast) c hc

/-- ANY complete list from zero to top constructs its basis of
the same carrier. Each inclusive prefix is a member of that list. -/
theorem basis_of_flag (s : List (Submodule k V)) (hs : s.IsChain step)
    (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k V,
      ∀ j : Fin N, Submodule.span k {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s := by
  let b := Module.finBasis k (⊥ : Submodule k V)
  have hb : ∀ j : Fin (finrank k (⊥ : Submodule k V)),
      LoweringBasis.initialSpan b (j.val+1) ∈ s := by
    intro j
    have hj := j.isLt
    simp only [finrank_bot] at hj
    omega
  obtain ⟨N,c,hc⟩ := along_list s s hs (fun _ h => h) ⊥ hh hl b hb
  exact ⟨N,c.map (Submodule.topEquiv : (⊤ : Submodule k V) ≃ₗ[k] V),hc⟩

end LocalDensityMass.CompleteFlagBasis

namespace LocalDensityMass.CompleteFlagBasis
open FiniteCoordinateSubcomodule
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {N : ℕ} (c : Basis (Fin N) k V) (T : Type u) [CommRing T] [Algebra k T]

/-- Scalar coordinates are the slices by the same basis functionals. -/
theorem scalar_coordinate (z : T ⊗[k] V) (i : Fin N) :
    (c.baseChange T).repr z i = slice (c.coord i) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Finsupp.zero_apply]
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul a v =>
    simp only [Basis.baseChange_repr_tmul,slice_tmul]
    simp [Algebra.smul_def,mul_comm]

/-- A later coordinate kills the entire scalar image of an earlier prefix. -/
theorem coordinate_zero_on_prefix (i j : Fin N) (hji : j < i)
    (z : T ⊗[k] V)
    (hz : z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T
      (Submodule.span k {v | ∃ t : Fin N, t.val < j.val+1 ∧ c t = v}).subtype)) :
    (c.baseChange T).repr z i = 0 := by
  classical
  let W := Submodule.span k {v | ∃ t : Fin N, t.val < j.val+1 ∧ c t = v}
  have hW : W ≤ LinearMap.ker (c.coord i) := by
    apply Submodule.span_le.mpr
    rintro v ⟨t,ht,rfl⟩
    have hti : t ≠ i := by intro he; subst t; omega
    simp [LinearMap.mem_ker,Basis.repr_self,hti]
  let φ : W.dualAnnihilator := ⟨c.coord i,(Submodule.mem_dualAnnihilator _).mpr
    (fun v hv => hW hv)⟩
  obtain ⟨w,rfl⟩ := hz
  rw [scalar_coordinate]
  exact SchemeLinear.slice_subspace_zero W φ T w

/-- Preserving every whole scalar prefix gives the upper matrix of
the same operator. Diagonal characters are unrestricted. -/
theorem preserves_upper (s : List (Submodule k V))
    (hc : ∀ j : Fin N,
      Submodule.span k {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)
    (f : Module.End T (T ⊗[k] V))
    (hf : ∀ W ∈ s, ∀ z : T ⊗[k] V,
      z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
      f z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)) :
    TriangularPoints.upper (LinearMap.toMatrix (c.baseChange T) (c.baseChange T) f) := by
  intro i j hji
  let W := Submodule.span k {v | ∃ t : Fin N, t.val < j.val+1 ∧ c t = v}
  have hj : c j ∈ W := Submodule.subset_span ⟨j,Nat.lt_succ_self j.val,rfl⟩
  have hz : (1 : T) ⊗ₜ[k] c j ∈
      LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) :=
    ⟨(1 : T) ⊗ₜ[k] (⟨c j,hj⟩ : W),rfl⟩
  have he := coordinate_zero_on_prefix c T i j hji _ (hf W (hc j) _ hz)
  simpa only [LinearMap.toMatrix_apply,Basis.baseChange_apply] using he

/-- The old scalar matrix in a new adapted basis. All linear
coordinate transport is proved before instantiating the carrier. -/
theorem preserves_conjugate_upper {d : ℕ} (b : Basis (Fin d) k V)
    (s : List (Submodule k V))
    (hc : ∀ j : Fin N,
      Submodule.span k {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)
    (M : Matrix (Fin d) (Fin d) T)
    (hf : ∀ W ∈ s, ∀ z : T ⊗[k] V,
      z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) →
      Matrix.toLin (b.baseChange T) (b.baseChange T) M z ∈
        LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype)) :
    TriangularPoints.upper (LoweringBasis.conjugate b c T M) := by
  have h := preserves_upper c T s hc (Matrix.toLin (b.baseChange T) (b.baseChange T) M) hf
  rw [← LoweringBasis.conjugate_scalar_matrix b c T,LinearMap.toMatrix_toLin] at h
  exact h

end LocalDensityMass.CompleteFlagBasis
