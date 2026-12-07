import LocalDensityMass.Lattice.IsSplitPolarDualBasis
import Mathlib.Algebra.CharP.Two

/-! The simultaneous upper-triangular column correction of polar-dual partners.
All choices remain internal to the IsSplit contract. The inverse
basis map realizes each correction column as its finite linear combination. -/
noncomputable section
namespace LocalDensityMass
open Module
universe u

/-- Correct the internal polar-dual partners to singular, mutually polar-orthogonal
vectors. This supplies the paired families, before a whole-space basis or isometry. -/
theorem isSplit_singularPolarPartners {k V : Type u} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (r : ℕ) (hB : Q.polarBilin.Nondegenerate)
    (hdim : Module.finrank k V = 2 * r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    ∃ (W : Submodule k V) (e : Basis (Fin r) k W) (g : Fin r → V),
      (∀ w : W, Q (w : V) = 0) ∧
      (∀ i j, Q.polarBilin (e i : V) (e j : V) = 0) ∧
      (∀ j, Q (g j) = 0) ∧
      (∀ i j, Q.polarBilin (e i : V) (g j) = if i = j then 1 else 0) ∧
      (∀ i j, Q.polarBilin (g i) (g j) = 0) := by
  classical
  obtain ⟨W, e, f, hW, hee, hef⟩ := isSplit_polarDualBasis Q r hB hdim hsplit
  have hs (v w : V) : Q.polarBilin v w = Q.polarBilin w v :=
    QuadraticMap.polar_comm Q v w
  have hWW (v w : W) : Q.polarBilin (v : V) (w : V) = 0 := by
    change Q ((v + w : W) : V) - Q (v : V) - Q (w : V) = 0
    rw [hW (v + w), hW v, hW w, sub_zero, sub_zero]
  have hzero (v : V) : Q.polarBilin v v = 0 := by
    change QuadraticMap.polar Q v v = 0
    rw [QuadraticMap.polar_self]
    exact CharTwo.two_nsmul _
  let a : Fin r → Fin r → k := fun i j =>
    if i = j then Q (f j) else if i < j then Q.polarBilin (f i) (f j) else 0
  let c : Fin r → W := fun j => e.equivFun.symm (fun i => a i j)
  have hcoord (i : Fin r) :
      (Q.polarBilin (f i)).comp W.subtype = e.coord i := by
    apply e.ext
    intro j
    change Q.polarBilin (f i) (e j : V) = e.repr (e j) i
    calc
      Q.polarBilin (f i) (e j : V) = Q.polarBilin (e j : V) (f i) := hs _ _
      _ = if j = i then 1 else 0 := hef j i
      _ = e.repr (e j) i := (e.repr_self_apply j i).symm
  have hfc (i j : Fin r) : Q.polarBilin (f i) (c j : V) = a i j := by
    change ((Q.polarBilin (f i)).comp W.subtype) (c j) = a i j
    rw [hcoord]
    exact e.coord_equivFun_symm i _
  have hcf (i j : Fin r) : Q.polarBilin (c i : V) (f j) = a j i := by
    rw [hs, hfc]
  have haa (i j : Fin r) :
      Q.polarBilin (f i) (f j) + (a i j + a j i) = 0 := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have hne : i ≠ j := ne_of_lt hij
      have hnlt : ¬ j < i := not_lt_of_ge (le_of_lt hij)
      simp only [a, if_neg hne, if_neg hne.symm, if_pos hij, if_neg hnlt, add_zero]
      exact CharTwo.add_self_eq_zero _
    · subst j
      rw [hzero]
      simp only [a, if_pos rfl, zero_add]
      exact CharTwo.add_self_eq_zero _
    · have hne : i ≠ j := ne_of_gt hij
      have hnlt : ¬ i < j := not_lt_of_ge (le_of_lt hij)
      simp only [a, if_neg hne, if_neg hne.symm, if_pos hij, if_neg hnlt, zero_add]
      rw [hs (f i) (f j)]
      exact CharTwo.add_self_eq_zero _
  let g : Fin r → V := fun j => f j + (c j : V)
  refine ⟨W, e, g, hW, hee, ?_, ?_, ?_⟩
  · intro j
    calc
      Q (g j) = Q (f j) + Q (c j : V) + Q.polarBilin (f j) (c j : V) :=
        QuadraticMap.map_add Q _ _
      _ = Q (f j) + Q (f j) := by
        rw [hW, hfc]
        simp only [a, if_pos rfl, add_zero]
      _ = 0 := CharTwo.add_self_eq_zero _
  · intro i j
    change Q.polarBilin (e i : V) (f j + (c j : V)) = _
    rw [LinearMap.BilinForm.add_right, hef, hWW, add_zero]
  · intro i j
    change Q.polarBilin (f i + (c i : V)) (f j + (c j : V)) = 0
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.add_right, hfc, hcf, hWW, add_zero]
    simpa only [add_assoc] using haa i j

end LocalDensityMass
