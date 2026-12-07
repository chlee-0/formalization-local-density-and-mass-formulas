import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelQuotientProperSupplier
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TensorProductEquations

/-! # Quadratic equations on the exterior flag tensor carrier

The placed tensor equation theorem iterates on the same carrier and with
the same parenthesization as the witness line. The equations first detect
decomposability of the individual factors.
-/

noncomputable section

open Module TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagEquations

open BorelQuotientProperSupplier ExteriorDecomposableLocus TensorProductEquations

universe u

section Factors

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]

/-- In positive degree this is exterior decomposability. In degree zero
the exterior factor is scalar and carries no decomposability condition. -/
def ExteriorFactorDecomposable : (r : ℕ) → (⋀[k]^r M) → Prop
  | 0, _ => True
  | r + 1, x => x ∈ Set.range (exteriorPower.ιMulti k (r + 1))

private def factorEquations : (r : ℕ) → Set (SymmetricAlgebra k (Dual k (⋀[k]^r M)))
  | 0 => ∅
  | r + 1 =>
      let b := Module.finBasis k (⋀[k]^(r + 1) M)
      {p | ∃ (η : ⋀[k]^r (Dual k M)) (ℓ : Dual k (ExteriorAlgebra k M)),
        contractionEquation b η ℓ = p}

private theorem factorEquations_homogeneous (r : ℕ) :
    factorEquations (k := k) (M := M) r ⊆
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (⋀[k]^r M)) 2 := by
  cases r with
  | zero => exact Set.empty_subset _
  | succ r =>
      rintro _ ⟨η, ℓ, rfl⟩
      exact contractionEquation_homogeneous (Module.finBasis k (⋀[k]^(r + 1) M)) η ℓ

private theorem vanishes_factorEquations_iff (r : ℕ) (x : ⋀[k]^r M) :
    Vanishes (factorEquations (k := k) (M := M) r) x ↔ ExteriorFactorDecomposable r x := by
  cases r with
  | zero =>
      constructor
      · intro _
        exact True.intro
      · intro _ p hp
        exact hp.elim
  | succ r =>
      let b := Module.finBasis k (⋀[k]^(r + 1) M)
      change _ ↔ x ∈ Set.range (exteriorPower.ιMulti k (r + 1))
      rw [decomposable_iff_eval_contractionEquations b x]
      constructor
      · exact fun h η ℓ ↦ h _ ⟨η, ℓ, rfl⟩
      · rintro h _ ⟨η, ℓ, rfl⟩
        exact h η ℓ

end Factors

variable {k M : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- Tensor the dependent family on the carrier. The empty tensor
is its terminal scalar. -/
noncomputable def flagTensor : {d : ℕ} → (W : Fin d → Submodule k M) →
    ((i : Fin d) → (topExteriorFactor G (W i)).carrier) → k → (exteriorFlagLine G W).carrier
  | 0, _, _, a => a
  | d + 1, W, v, a =>
      v 0 ⊗ₜ[k] flagTensor (fun i : Fin d ↦ W i.succ) (fun i ↦ v i.succ) a

/-- Iterate the quadratic systems on the same tensor parenthesization. -/
noncomputable def flagEquations : {d : ℕ} → (W : Fin d → Submodule k M) →
    Set (SymmetricAlgebra k (Dual k (exteriorFlagLine G W).carrier))
  | 0, _ => ∅
  | d + 1, W =>
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G (fun i : Fin d ↦ W i.succ)
      tensorEquations (Module.finBasis k head.carrier) (Module.finBasis k tail.carrier)
        (factorEquations (k := k) (M := M) (Module.finrank k (W 0))) (flagEquations (fun i : Fin d ↦ W i.succ))

theorem flagEquations_homogeneous {d : ℕ} (W : Fin d → Submodule k M) :
    flagEquations G W ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Dual k (exteriorFlagLine G W).carrier) 2 := by
  induction d with
  | zero => exact Set.empty_subset _
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G W'
      exact tensorEquations_homogeneous (Module.finBasis k head.carrier)
        (Module.finBasis k tail.carrier)
        (factorEquations (k := k) (M := M) (Module.finrank k (W 0))) (flagEquations G W')
        (factorEquations_homogeneous (k := k) (M := M) (Module.finrank k (W 0))) (ih W')

/-- A nonzero solution on the carrier admits a dependent family of
decomposable exterior factors in flag order, with its terminal scalar. -/
theorem vanishes_flagEquations_iff {d : ℕ} (W : Fin d → Submodule k M)
    (t : (exteriorFlagLine G W).carrier) (ht : t ≠ 0) :
    Vanishes (flagEquations G W) t ↔
      ∃ (v : (i : Fin d) → (topExteriorFactor G (W i)).carrier) (a : k),
        t = flagTensor G W v a ∧ ∀ i, ExteriorFactorDecomposable (Module.finrank k (W i)) (v i) := by
  induction d with
  | zero =>
      constructor
      · intro _
        exact ⟨fun i ↦ i.elim0, t, rfl, fun i ↦ i.elim0⟩
      · intro _ p hp
        exact hp.elim
  | succ d ih =>
      let W' : Fin d → Submodule k M := fun i ↦ W i.succ
      let head := topExteriorFactor G (W 0)
      let tail := exteriorFlagLine G W'
      let headEquations : Set (SymmetricAlgebra k (Dual k head.carrier)) :=
        factorEquations (k := k) (M := M) (Module.finrank k (W 0))
      let tailEquations : Set (SymmetricAlgebra k (Dual k tail.carrier)) := flagEquations G W'
      have hstep : Vanishes (flagEquations G W) t ↔
          ∃ (x : head.carrier) (y : tail.carrier),
            t = x ⊗ₜ[k] y ∧ Vanishes headEquations x ∧ Vanishes tailEquations y :=
        vanishes_tensorEquations_iff (Module.finBasis k head.carrier) (Module.finBasis k tail.carrier)
          headEquations tailEquations
          (factorEquations_homogeneous (k := k) (M := M) (Module.finrank k (W 0)))
          (flagEquations_homogeneous G W') t ht
      refine hstep.trans ?_
      have tail_ne_zero (x : head.carrier) (y : tail.carrier) (hxy : t = x ⊗ₜ[k] y) :
          y ≠ 0 := by
        intro he
        apply ht
        have hzero : x ⊗ₜ[k] y = (0 : head.carrier ⊗[k] tail.carrier) := by
          simp only [he, TensorProduct.tmul_zero]
        exact hxy.trans hzero
      constructor
      · rintro ⟨x, y, hxy, hx, hy⟩
        have hy0 := tail_ne_zero x y hxy
        obtain ⟨v, a, hva, hv⟩ := (ih W' y hy0).mp hy
        let w : (i : Fin (d + 1)) → (topExteriorFactor G (W i)).carrier := Fin.cons x v
        refine ⟨w, a, ?_, ?_⟩
        · change t = w 0 ⊗ₜ[k] flagTensor G W' (fun i ↦ w i.succ) a
          simp only [w, Fin.cons_zero, Fin.cons_succ]
          exact hxy.trans (congrArg (fun z : tail.carrier ↦ x ⊗ₜ[k] z) hva)
        · refine Fin.cases ?_ (fun j ↦ ?_)
          · simpa only [w, Fin.cons_zero] using (vanishes_factorEquations_iff (Module.finrank k (W 0)) x).mp hx
          · simpa only [w, Fin.cons_succ, W'] using hv j
      · rintro ⟨v, a, hva, hv⟩
        let w : (i : Fin d) → (topExteriorFactor G (W' i)).carrier := fun i ↦ v i.succ
        let y := flagTensor G W' w a
        have hxy : t = v 0 ⊗ₜ[k] y := hva
        have hy0 := tail_ne_zero (v 0) y hxy
        exact ⟨v 0, y, hxy, (vanishes_factorEquations_iff (Module.finrank k (W 0)) (v 0)).mpr (hv 0),
          (ih W' y hy0).mpr ⟨w, a, rfl, fun i ↦ hv i.succ⟩⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagEquations
