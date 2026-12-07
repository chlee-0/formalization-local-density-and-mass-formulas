import LocalDensityMass.Foundations.FlagVarieties.CoactionLoweringFlagsBasic
import LocalDensityMass.Lattice.LoweringBasisExtensionBasic

/-! Adapted ordered bases for whole base-field coaction flags. The tensor
quotient equations, rather than rational-point matrices, are retained. -/
noncomputable section
open Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)

/-- Exact quotient equations persist on enlarging the subspace. -/
theorem projection_zero_mono {S W : Submodule k V} (hSW : S ≤ W)
    (z : V ⊗[k] R) (hz : TensorProduct.map S.mkQ LinearMap.id z = 0) :
    TensorProduct.map W.mkQ LinearMap.id z = 0 := by
  let q : V ⧸ S →ₗ[k] V ⧸ W := S.mapQ W LinearMap.id hSW
  have he : TensorProduct.map W.mkQ (LinearMap.id : R →ₗ[k] R) =
      (TensorProduct.map q LinearMap.id).comp (TensorProduct.map S.mkQ LinearMap.id) := by
    ext v r
    rfl
  rw [he,LinearMap.comp_apply,hz,map_zero]

/-- Earlier basis vectors contain the entire coaction difference. -/
def adapted {S : Submodule k V} {n : ℕ} (b : Basis (Fin n) k S) : Prop :=
  ∀ j : Fin n, TensorProduct.map (LoweringBasis.initialSpan b j.val).mkQ LinearMap.id
    (defect δ (b j).val) = 0

variable [Module.Finite k V]

/-- Complement extension preserves earlier vectors AND their full
coaction equations, including steps of dimension greater than one. -/
theorem extend_adapted {S W : Submodule k V} {n : ℕ} (b : Basis (Fin n) k S)
    (hb : adapted δ b) (hSW : S ≤ W)
    (hLower : ∀ x ∈ W, TensorProduct.map S.mkQ LinearMap.id (defect δ x) = 0) :
    ∃ m : ℕ, ∃ c : Basis (Fin (n+m)) k W, adapted δ c := by
  classical
  obtain ⟨m,c,hc⟩ := LoweringBasis.extend_basis hSW b
  refine ⟨m,c,?_⟩
  intro j
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val,hj⟩
    have he : j = i.castAdd m := Fin.ext rfl
    rw [he,hc]
    apply projection_zero_mono _ (defect δ (b i).val) (hb i)
    apply Submodule.span_mono
    rintro x ⟨t,ht,rfl⟩
    exact ⟨t.castAdd m,ht,hc t⟩
  · have hn : n ≤ j.val := Nat.le_of_not_gt hj
    have hle : S ≤ LoweringBasis.initialSpan c j.val := by
      rw [← LoweringBasis.initialSpan_eq b c hc]
      apply Submodule.span_mono
      rintro x ⟨t,ht,hx⟩
      exact ⟨t,lt_of_lt_of_le ht hn,hx⟩
    exact projection_zero_mono hle _ (hLower (c j).val (c j).property)

/-- Follow the base-field list without losing any tensor equation. -/
theorem along_list (s : List (Submodule k V)) (hs : s.IsChain (loweringStep δ))
    (S : Submodule k V) (hhead : s.head? = some S) (hlast : s.getLast? = some ⊤)
    {n : ℕ} (b : Basis (Fin n) k S) (hb : adapted δ b) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (⊤ : Submodule k V), adapted δ c := by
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
      obtain ⟨m,c,hc⟩ := extend_adapted δ b hb hh.1.1.le hh.1.2
      exact ih hh.2 W rfl (List.getLast?_cons_cons.symm.trans hlast) c hc

/-- Whole base-field coaction lowering list constructs its ordered
basis, with exact quotient identity at every basis prefix. -/
theorem basis_of_flag (hf : hasLoweringFlag δ ⊥) :
    ∃ N : ℕ, ∃ b : Basis (Fin N) k V,
      ∀ j : Fin N, TensorProduct.map
        (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
        (defect δ (b j)) = 0 := by
  obtain ⟨s,hs,hh,hl⟩ := hf
  let b₀ := Module.finBasis k (⊥ : Submodule k V)
  have hb₀ : adapted δ b₀ := by
    intro j
    have hz : (b₀ j).val = 0 := congrArg (fun x : (⊥ : Submodule k V) => (x : V))
      (Subsingleton.elim (b₀ j) 0)
    rw [hz,map_zero,map_zero]
  obtain ⟨N,c,hc⟩ := along_list δ s hs ⊥ hh hl b₀ hb₀
  refine ⟨N,c.map (Submodule.topEquiv : (⊤ : Submodule k V) ≃ₗ[k] V),?_⟩
  intro j
  change TensorProduct.map
    (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ (c i).val = x}).mkQ LinearMap.id
    (defect δ (c j).val) = 0
  exact hc j

omit [Module.Finite k V] in
/-- A lower/diagonal basis functional annihilates the entire coaction defect,
via the prefix quotient map, without a point-density argument. -/
theorem coefficient_defect_zero {N : ℕ} (b : Basis (Fin N) k V)
    (hb : ∀ j : Fin N, TensorProduct.map
      (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
      (defect δ (b j)) = 0) (i j : Fin N) (hji : j ≤ i) :
    coefficient (b.coord i) (defect δ (b j)) = 0 := by
  classical
  let S := Submodule.span k {x | ∃ t : Fin N, t.val < j.val ∧ b t = x}
  have hS : S ≤ LinearMap.ker (b.coord i) := by
    apply Submodule.span_le.mpr
    rintro x ⟨t,ht,rfl⟩
    have hti : t ≠ i := by
      intro he
      subst t
      exact (not_lt_of_ge hji) ht
    simp [LinearMap.mem_ker,Basis.repr_self,hti]
  let φ : V ⧸ S →ₗ[k] k := S.liftQ (b.coord i) hS
  have he : coefficient (b.coord i) =
      (TensorProduct.lid k R).toLinearMap.comp
        ((TensorProduct.map φ LinearMap.id).comp (TensorProduct.map S.mkQ LinearMap.id)) := by
    ext v r
    rfl
  rw [he,LinearMap.comp_apply,LinearMap.comp_apply,hb,map_zero,map_zero]

omit [Module.Finite k V] in
/-- Entire universal coaction coefficients on/below diagonal equal identity. -/
theorem coefficient_entries {N : ℕ} (b : Basis (Fin N) k V)
    (hb : ∀ j : Fin N, TensorProduct.map
      (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
      (defect δ (b j)) = 0) (i j : Fin N) (hji : j ≤ i) :
    coefficient (b.coord i) (δ (b j)) = (1 : Matrix (Fin N) (Fin N) R) i j := by
  classical
  have h := coefficient_defect_zero δ b hb i j hji
  change coefficient (b.coord i) (δ (b j)-b j ⊗ₜ[k] (1 : R)) = 0 at h
  rw [map_sub] at h
  have hh := sub_eq_zero.mp h
  simpa [coefficient,Matrix.one_apply,Basis.repr_self,Finsupp.single_apply,eq_comm] using hh
end LocalDensityMass.CoactionInvariants
