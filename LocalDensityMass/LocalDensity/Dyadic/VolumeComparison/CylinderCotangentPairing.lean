import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Ring

/-! Specialize a localized coordinate differential frame at the
integral point before taking its dual. The two bases below are the coordinate
and invariant bases after scalar specialization. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open scoped TensorProduct

section Pairing

variable {A S N H : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [AddCommGroup N] [Module S N] [AddCommGroup H] [Module A H] {d : ℕ}

/-- The dual of the coordinate basis specializes to an integral basis of
the identity cotangent dual. Its evaluations on the specialized invariant
basis are the localized pairings. -/
theorem choCylinder_integralDualBasis
    (y : S →ₐ[A] A) (bc bi : Module.Basis (Fin d) S N) (b : Module.Basis (Fin d) A H) :
    letI : Algebra S A := y.toAlgebra
    ∃ ell : Module.Basis (Fin d) A (H →ₗ[A] A),
      ∃ δ : Fin d → N →ₗ[S] A,
        (∀ j l, δ j (bc l) = (if j = l then 1 else 0)) ∧
        ∀ j l, δ j (bi l) = ell j (b l) := by
  letI : Algebra S A := y.toAlgebra
  let P := A ⊗[S] N
  let c := bc.baseChange A
  let i := bi.baseChange A
  let e : P ≃ₗ[A] H := i.equivFun.trans b.equivFun.symm
  let E : (P →ₗ[A] A) ≃ₗ[A] (H →ₗ[A] A) := e.arrowCongr (LinearEquiv.refl A A)
  let ell := c.dualBasis.map E
  let δ (j : Fin d) : N →ₗ[S] A :=
    ((c.dualBasis j).restrictScalars S).comp (TensorProduct.mk S A N 1)
  have hδ (j : Fin d) (ω : N) : δ j ω = c.dualBasis j (1 ⊗ₜ[S] ω) := rfl
  refine ⟨ell, δ, ?_, ?_⟩
  · intro j l
    rw [hδ, ← Module.Basis.baseChange_apply, Module.Basis.dualBasis_apply_self]
    by_cases h : j = l
    · simp [h]
    · simp [h, Ne.symm h]
  · intro j l
    have he : e (i l) = b l := by
      change b.equivFun.symm (i.equivFun (i l)) = b l
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self]
    rw [hδ, ← Module.Basis.baseChange_apply]
    change c.dualBasis j (i l) = ell j (b l)
    rw [Module.Basis.map_apply, LinearEquiv.arrowCongr_apply]
    change _ = c.dualBasis j (e.symm (b l))
    rw [← he, e.symm_apply_apply]

end Pairing

section Jet

variable {A S K W : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [NontriviallyNormedField K] [Algebra A K]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- Directional derivatives of the evaluations of an analytic family of
points define a derivation at its value, with the ordinary Leibniz
rule. This is the field first jet of the same localized algebra point. -/
def choCylinder_evaluationDerivation
    (x : W → S →ₐ[A] K) (a v : W)
    (h : ∀ b : S, DifferentiableAt K (fun w => x w b) a) :
    letI : Algebra S K := (x a).toAlgebra
    Derivation A S K := by
  letI : Algebra S K := (x a).toAlgebra
  exact {
    toLinearMap := {
      toFun := fun b => fderiv K (fun w => x w b) a v
      map_add' := fun b c => by
        simp only [map_add, fderiv_fun_add (h b) (h c), ContinuousLinearMap.add_apply]
      map_smul' := fun r b => by
        have he : (fun w => x w (r • b)) = fun w => algebraMap A K r • x w b := by
          funext w
          rw [Algebra.smul_def, map_mul, AlgHom.commutes] <;> rfl
        rw [he, fderiv_fun_const_smul (h b)]
        simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply, Algebra.smul_def,
          smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] }
    map_one_eq_zero' := by
      change fderiv K (fun w => x w 1) a v = 0
      simp only [map_one, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    leibniz' := fun b c => by
      change fderiv K (fun w => x w (b * c)) a v =
        x a b * fderiv K (fun w => x w c) a v + x a c * fderiv K (fun w => x w b) a v
      simp only [map_mul, fderiv_fun_mul (h b) (h c), ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] }

/-- The integral localized pairing realizes all first jets once its
evaluations on the genuine basis of coordinate differentials agree.
The depth factor is *inside* the pairing, not a mass normalization. -/
theorem choCylinder_evaluationJet_eq
    (x : W → S →ₐ[A] K) (a v : W)
    (h : ∀ b : S, DifferentiableAt K (fun w => x w b) a)
    (y : S →ₐ[A] A) (hy : x a = (Algebra.ofId A K).comp y)
    (scale : A) {ι : Type*} (b : Module.Basis ι S Ω[S⁄A]) (t : ι → S)
    (ht : ∀ j, b j = KaehlerDifferential.D A S (t j))
    (δ : letI : Algebra S A := y.toAlgebra; Ω[S⁄A] →ₗ[S] A)
    (hcoord : ∀ j, fderiv K (fun w => x w (t j)) a v =
      algebraMap A K (scale * (δ (b j)))) :
    ∀ r : S, fderiv K (fun w => x w r) a v =
      algebraMap A K (scale * δ (KaehlerDifferential.D A S r)) := by
  letI : Algebra S A := y.toAlgebra
  letI : Algebra S K := (x a).toAlgebra
  letI : IsScalarTower A S K := IsScalarTower.of_algHom (x a)
  let jet := choCylinder_evaluationDerivation x a v h
  let φ : Ω[S⁄A] →ₗ[S] K := {
    toFun := fun ω => algebraMap A K (scale * δ ω)
    map_add' := by intro ω ζ; simp only [map_add, mul_add]
    map_smul' := by
      intro s ω
      change algebraMap A K (scale * δ (s • ω)) = (x a s) * algebraMap A K (scale * δ ω)
      rw [map_smul, show s • δ ω = y s * δ ω from rfl, hy]
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, map_mul]
      ring }
  have he : jet.liftKaehlerDifferential = φ := by
    apply b.ext
    intro j
    rw [ht j, Derivation.liftKaehlerDifferential_comp_D]
    change fderiv K (fun w => x w (t j)) a v = _
    exact (hcoord j).trans (congrArg (fun ω => algebraMap A K (scale * δ ω)) (ht j))
  intro r
  have hh := DFunLike.congr_fun he (KaehlerDifferential.D A S r)
  rw [Derivation.liftKaehlerDifferential_comp_D] at hh
  exact hh

end Jet

end LocalDensityMass.Manuscript.Section08
