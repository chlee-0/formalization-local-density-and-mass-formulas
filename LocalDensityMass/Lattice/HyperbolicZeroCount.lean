import LocalDensityMass.LocalDensity.Dyadic.DensityResidualSplitHyperbolic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Split zero-vector counting on the hyperbolic form and the same
residual quotient. This supplies isotropic-vector counts, not group orders. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass
universe u

private theorem dotKernel_card {k : Type u} [Field k] [Fintype k]
    (r : ℕ) (x : Fin (r+1) → k) (hx : x ≠ 0) :
    Nat.card {y : Fin (r+1) → k // ∑ j, x j * y j = 0} = Nat.card k ^ r := by
  classical
  let f : Module.Dual k (Fin (r+1) → k) := dotProductEquiv k (Fin (r+1)) x
  have hf : f ≠ 0 := by
    intro hf
    apply hx
    apply (dotProductEquiv k (Fin (r+1))).injective
    exact hf.trans (map_zero (dotProductEquiv k (Fin (r+1)))).symm
  have hd : Module.finrank k (Fin (r+1) → k) = r+1 := by
    simp [Module.finrank_pi]
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have he : Module.finrank k f.ker = r := by rw [hd] at hk; omega
  let e : {y : Fin (r+1) → k // ∑ j, x j * y j = 0} ≃ f.ker :=
    Equiv.subtypeEquivRight (fun y => by change (∑ j, x j * y j) = 0 ↔ f y = 0; rfl)
  calc
    Nat.card {y : Fin (r+1) → k // ∑ j, x j * y j = 0} = Nat.card f.ker := Nat.card_congr e
    _ = Nat.card k ^ Module.finrank k f.ker := Module.natCard_eq_pow_finrank (K := k)
    _ = Nat.card k ^ r := by rw [he]

private theorem dotZero_card {k : Type u} [Field k] [Fintype k] [DecidableEq k]
    (r : ℕ) (x : Fin (r+1) → k) :
    Nat.card {y : Fin (r+1) → k // ∑ j, x j * y j = 0} =
      if x = 0 then Nat.card k ^ (r+1) else Nat.card k ^ r := by
  classical
  by_cases hx : x = 0
  · subst x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, if_pos rfl,
      Nat.card_subtype_true, Nat.card_fun, Nat.card_fin, ite_true]
  · rw [if_neg hx]
    exact dotKernel_card r x hx

private def hyperbolicZerosEquiv (k : Type u) [Field k] (r : ℕ) :
    {z : Fin r → k × k // (QuadraticMap.pi (fun _ : Fin r =>
      QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) z = 0} ≃
      Σ x : Fin r → k, {y : Fin r → k // ∑ j, x j * y j = 0} where
  toFun z := ⟨fun j => (z.val j).1, ⟨fun j => (z.val j).2, by
    simpa only [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] using z.property⟩⟩
  invFun z := ⟨fun j => (z.1 j, z.2.val j), by
    simpa only [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply,
      LinearMap.fst_apply, LinearMap.snd_apply] using z.2.property⟩
  left_inv z := by apply Subtype.ext; funext j; exact Prod.eta (z.val j)
  right_inv z := by rcases z with ⟨x, ⟨y, hy⟩⟩; rfl

/-- Every finite-field hyperbolic form has this exact zero count, including r=0. -/
theorem hyperbolic_zero_card (k : Type u) [Field k] [Fintype k] (r : ℕ) :
    Nat.card {z : Fin r → k × k // (QuadraticMap.pi (fun _ : Fin r =>
      QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) z = 0} =
      Nat.card k ^ r + (Nat.card k ^ r - 1) * Nat.card k ^ (r-1) := by
  classical
  cases r with
  | zero =>
    have hc : Nat.card {z : Fin 0 → k × k // (QuadraticMap.pi (fun _ : Fin 0 =>
        QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) z = 0} = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      exact ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, by simp⟩⟩⟩
    simpa using hc
  | succ r =>
    rw [Nat.card_congr (hyperbolicZerosEquiv k (r+1)), Nat.card_sigma]
    simp_rw [dotZero_card]
    rw [Finset.sum_ite (s := Finset.univ) (p := fun x : Fin (r+1) → k => x = 0)
      (fun _ => Nat.card k ^ (r+1)) (fun _ => Nat.card k ^ r)]
    have hc : (Finset.univ.filter (fun x : Fin (r+1) → k => ¬x = 0)).card =
        Nat.card k ^ (r+1) - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0)]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.card_eq_fintype_card]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_eq', Finset.mem_univ,
      if_true, Finset.card_singleton, Nat.cast_id, one_mul, hc, Nat.add_sub_cancel]

private theorem card_remove_point {α : Type u} [Fintype α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Count ALL nonzero singular vectors, not singular lines; r=0 gives zero. -/
theorem hyperbolic_nonzeroZero_card (k : Type u) [Field k] [Fintype k] (r : ℕ) :
    Nat.card {z : Fin r → k × k // (QuadraticMap.pi (fun _ : Fin r =>
      QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))) z = 0 ∧ z ≠ 0} =
      (Nat.card k ^ r - 1) * (Nat.card k ^ (r-1) + 1) := by
  classical
  let H := QuadraticMap.pi (fun _ : Fin r =>
    QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))
  let Z := {z : Fin r → k × k // H z = 0}
  let z0 : Z := ⟨0, H.map_zero⟩
  let e : {z : Z // z ≠ z0} ≃ {z : Fin r → k × k // H z = 0 ∧ z ≠ 0} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, fun hz => z.property (Subtype.ext hz)⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, fun hz => z.property.2 (congrArg Subtype.val hz)⟩
      left_inv := by intro z; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro z; apply Subtype.ext; rfl }
  calc
    Nat.card {z : Fin r → k × k // H z = 0 ∧ z ≠ 0} = Nat.card {z : Z // z ≠ z0} :=
      (Nat.card_congr e).symm
    _ = Nat.card Z - 1 := card_remove_point z0
    _ = (Nat.card k ^ r - 1) * (Nat.card k ^ (r-1) + 1) := by
      rw [hyperbolic_zero_card k r]
      have hp : 0 < Nat.card k ^ r := pow_pos (Nat.card_pos) r
      have ha : Nat.card k ^ r - 1 + 1 = Nat.card k ^ r := Nat.sub_add_cancel (by omega)
      have hb : 1 ≤ Nat.card k ^ r + (Nat.card k ^ r - 1) * Nat.card k ^ (r-1) := by omega
      have hc := Nat.sub_add_cancel hb
      nlinarith [ha, hc]

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Exact zero count on the same even residual quotient under splitness. -/
theorem density_residualSplit_zero_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card {v : L.Residual D i // L.residualQuadratic D i v = 0} =
      Nat.card κ ^ (L.residualDimension D i/2) +
        (Nat.card κ ^ (L.residualDimension D i/2) - 1) *
          Nat.card κ ^ (L.residualDimension D i/2-1) := by
  letI := L.residualModule D i
  obtain ⟨e⟩ := (L.density_residualIsSplit_iff_hyperbolicIsometry D i heven).mp hsplit
  let e0 : {z : Fin (L.residualDimension D i / 2) → κ × κ //
      (QuadraticMap.pi (fun _ : Fin (L.residualDimension D i / 2) =>
        QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))) z = 0} ≃
      {v : L.Residual D i // L.residualQuadratic D i v = 0} :=
    e.toLinearEquiv.toEquiv.subtypeEquiv (fun z => by
      change _ = 0 ↔ L.residualQuadratic D i (e z) = 0
      rw [e.map_app z])
  exact (Nat.card_congr e0).symm.trans (hyperbolic_zero_card κ _)

/-- All nonzero singular vectors in the split residual quotient. -/
theorem density_residualSplit_nonzeroZero_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card {v : L.Residual D i // L.residualQuadratic D i v = 0 ∧ v ≠ 0} =
      (Nat.card κ ^ (L.residualDimension D i/2) - 1) *
        (Nat.card κ ^ (L.residualDimension D i/2-1) + 1) := by
  letI := L.residualModule D i
  obtain ⟨e⟩ := (L.density_residualIsSplit_iff_hyperbolicIsometry D i heven).mp hsplit
  let e0 : {z : Fin (L.residualDimension D i / 2) → κ × κ //
      (QuadraticMap.pi (fun _ : Fin (L.residualDimension D i / 2) =>
        QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ))) z = 0 ∧ z ≠ 0} ≃
      {v : L.Residual D i // L.residualQuadratic D i v = 0 ∧ v ≠ 0} :=
    e.toLinearEquiv.toEquiv.subtypeEquiv (fun z => by
    have he0 : e z = 0 ↔ z = 0 :=
      ⟨fun hz => e.injective (hz.trans e.map_zero.symm), fun hz => by subst z; exact e.toLinearEquiv.map_zero⟩
    change _ = 0 ∧ z ≠ 0 ↔ L.residualQuadratic D i (e z) = 0 ∧ e z ≠ 0
    rw [e.map_app z]
    exact and_congr Iff.rfl (not_congr he0).symm)
  exact (Nat.card_congr e0).symm.trans (hyperbolic_nonzeroZero_card κ _)

end BasedLattice
end LocalDensityMass
