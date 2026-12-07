import LocalDensityMass.Foundations.GroupSchemes.IsSplitSingularPartners
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Normal form for the full-polar IsSplit contract.
The corrected partners define the map which is promoted to an equivalence;
the quadratic identity is proved on every coordinate vector. -/
noncomputable section
namespace LocalDensityMass
open Module
universe u

/-- A split quadratic form with nondegenerate full polar is isometric to the
sum of coordinate products, including the empty-dimensional case. -/
theorem isSplit_hyperbolicIsometry {k V : Type u} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (r : ℕ) (hB : Q.polarBilin.Nondegenerate)
    (hdim : Module.finrank k V = 2 * r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    Nonempty ((QuadraticMap.pi (fun _ : Fin r =>
      QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))).IsometryEquiv Q) := by
  classical
  obtain ⟨W, e, g, hW, hee, hg, heg, hgg⟩ :=
    isSplit_singularPolarPartners Q r hB hdim hsplit
  have hs (v w : V) : Q.polarBilin v w = Q.polarBilin w v :=
    QuadraticMap.polar_comm Q v w
  have hadd (v w : V) : Q (v + w) = Q v + Q w + Q.polarBilin v w :=
    QuadraticMap.map_add Q v w
  have hWW (v w : W) : Q.polarBilin (v : V) (w : V) = 0 := by
    change Q ((v + w : W) : V) - Q (v : V) - Q (w : V) = 0
    rw [hW (v + w), hW v, hW w, sub_zero, sub_zero]
  have hcoord (i : Fin r) :
      (Q.polarBilin (g i)).comp W.subtype = e.coord i := by
    apply e.ext
    intro j
    change Q.polarBilin (g i) (e j : V) = e.repr (e j) i
    rw [hs, heg]
    exact (e.repr_self_apply j i).symm
  let p : (Fin r → k × k) →ₗ[k] (Fin r → k) :=
    LinearMap.pi (fun i => (LinearMap.fst k k k).comp (LinearMap.proj i))
  let E : (Fin r → k × k) →ₗ[k] V :=
    W.subtype.comp (e.equivFun.symm.toLinearMap.comp p)
  let G : (Fin r → k × k) →ₗ[k] V :=
    ∑ i : Fin r, ((LinearMap.snd k k k).comp (LinearMap.proj i)).smulRight (g i)
  have hE (z : Fin r → k × k) :
      E z = (e.equivFun.symm (fun i => (z i).1) : V) := rfl
  have hG (z : Fin r → k × k) : G z = ∑ i, (z i).2 • g i := by
    simp [G]
  have hge (z : Fin r → k × k) (i : Fin r) :
      Q.polarBilin (g i) (E z) = (z i).1 := by
    change ((Q.polarBilin (g i)).comp W.subtype) (e.equivFun.symm (p z)) = _
    rw [hcoord]
    exact e.coord_equivFun_symm i _
  have heg' (z : Fin r → k × k) (i : Fin r) :
      Q.polarBilin (E z) (g i) = (z i).1 := by rw [hs, hge]
  have heE (z : Fin r → k × k) (i : Fin r) :
      Q.polarBilin (e i : V) (E z) = 0 := by rw [hE]; exact hWW _ _
  have heG (z : Fin r → k × k) (i : Fin r) :
      Q.polarBilin (e i : V) (G z) = (z i).2 := by
    rw [hG]
    simp [map_sum, map_smul, heg]
  have hgG (z : Fin r → k × k) (i : Fin r) :
      Q.polarBilin (g i) (G z) = 0 := by
    rw [hG]
    simp [map_sum, map_smul, hgg]
  have hQG (z : Fin r → k × k) : Q (G z) = 0 := by
    rw [hG]
    have hsum (s : Finset (Fin r)) : Q (∑ i ∈ s, (z i).2 • g i) = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd, Q.map_smul, hg, ih]
        have hp : Q.polarBilin ((z a).2 • g a) (∑ i ∈ s, (z i).2 • g i) = 0 := by
          simp [map_sum, map_smul, LinearMap.smul_apply, hgg]
        rw [hp]
        simp
    exact hsum Finset.univ
  let phi : (Fin r → k × k) →ₗ[k] V := E + G
  have hQ (z : Fin r → k × k) : Q (phi z) = ∑ i, (z i).1 * (z i).2 := by
    change Q (E z + G z) = _
    rw [hadd, hQG, hE, hW, zero_add, zero_add, ← hE, hG]
    simp [map_sum, map_smul, heg', mul_comm]
  have hinj : Function.Injective phi := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hy (i : Fin r) : (z i).2 = 0 := by
      have h := congrArg (fun v => Q.polarBilin (e i : V) v) hz
      simpa only [phi, LinearMap.add_apply, LinearMap.BilinForm.add_right,
        heE, heG, zero_add, map_zero] using h
    have hx (i : Fin r) : (z i).1 = 0 := by
      have h := congrArg (fun v => Q.polarBilin (g i) v) hz
      simpa only [phi, LinearMap.add_apply, LinearMap.BilinForm.add_right,
        hge, hgG, add_zero, map_zero] using h
    funext i
    exact Prod.ext (hx i) (hy i)
  have hdim' : Module.finrank k (Fin r → k × k) = Module.finrank k V := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod, hdim, Nat.mul_comm]
  let L := LinearEquiv.ofInjectiveOfFinrankEq phi hinj hdim'
  refine ⟨{ toLinearEquiv := L, map_app' := ?_ }⟩
  intro z
  change Q (phi z) = _
  simpa only [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply,
    LinearMap.fst_apply, LinearMap.snd_apply] using hQ z

end LocalDensityMass
