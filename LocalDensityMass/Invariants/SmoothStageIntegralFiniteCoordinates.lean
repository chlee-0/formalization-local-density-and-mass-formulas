import LocalDensityMass.Invariants.SmoothStageFiniteResidueCoordinates

/-! The integral and finite coordinates of one determinant chart. -/

noncomputable section

open IsLocalRing
open LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- Integral evaluation and every positive-depth finite evaluation use the same
étale chart and unit transition determinant on the terminal stage.
The coordinates of the reduction are the reductions of the coordinates. -/
theorem density_smoothStageIntegralFiniteCoordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let b := L.integralInvariantBasis D m hm
    let J (r : ℕ) := Ideal.span ({D.uniformizer ^ r} : Set A)
    let R := CongruenceRing D.uniformizer
    let red (r : ℕ) : A →ₐ[A] R r := Ideal.Quotient.mkₐ A (J r)
    let s := D.densityQuotientReductionLE
    let P := {x : B →ₐ[A] A // (red 1).comp x = z}
    let Pr (r : ℕ) (hr : 0 < r) := {w : B →ₐ[A] R r // (s 1 r hr).comp w = z}
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] R 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A)
          (Localization.Away f)) ∧
      (∃ (ea : ULift.{u} (Fin d) ≃ Fin d)
        (c : Module.Basis (ULift.{u} (Fin d)) (Localization.Away f) Ω[Localization.Away f⁄A]),
        (∀ j, c j = KaehlerDifferential.D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
          IsUnit (((awayChart_cotangentBasis b f).reindex ea.symm).det c)) ∧
      let C := {v : ULift.{u} (Fin d) → A // ∀ j, red 1 (v j) = z' (i (MvPolynomial.X j))}
      let Cr (r : ℕ) (hr : 0 < r) :=
        {v : ULift.{u} (Fin d) → R r // ∀ j, s 1 r hr (v j) = z' (i (MvPolynomial.X j))}
      ∃ (e : P ≃ C) (er : ∀ r hr, Pr r hr ≃ Cr r hr),
        (∀ (x : P) (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j))) ∧
        (∀ r hr (w : Pr r hr) (y : Localization.Away f →ₐ[A] R r),
          y.comp (Algebra.algHom A B (Localization.Away f)) = w.val →
          ∀ j, (er r hr w).val j = y (i (MvPolynomial.X j))) ∧
        ∀ (r : ℕ) (hr : 0 < r) (x : P),
          ∃ w : Pr r hr, w.val = (red r).comp x.val ∧
            (er r hr w).val = fun j => red r ((e x).val j) := by
  intro B d b J R red s P Pr
  obtain ⟨f, i, z', hf, hz, he, e, heval, hb, _⟩ :=
    L.density_smoothStageResidueChart D m hm z
  have hJ (r : ℕ) : J r = maximalIdeal A ^ r := by
    change Ideal.span ({D.uniformizer ^ r} : Set A) = maximalIdeal A ^ r
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨er, hEval, _⟩ := awayChart_finiteQuotientCoordinates J hJ f i he z z' hz
  refine ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, ?_⟩
  have h₁ : J 1 = maximalIdeal A := (hJ 1).trans (pow_one _)
  let : (J 1).IsMaximal := h₁.symm ▸ inferInstanceAs ((maximalIdeal A).IsMaximal)
  let : Field (R 1) := Ideal.Quotient.field (J 1)
  let : IsLocalHom (red 1).toRingHom :=
    IsLocalHom.of_surjective (red 1).toRingHom Ideal.Quotient.mk_surjective
  intro r hr x
  let j := Algebra.algHom A B (Localization.Away f)
  let eAway := awayChart_residueFibreEquiv (red 1) f z'
  let x' : {w : B →ₐ[A] A // (red 1).comp w = z'.comp j} :=
    ⟨x.val, x.property.trans hz.symm⟩
  let y := (eAway.symm x').val
  have hy : y.comp j = x.val := congrArg Subtype.val (eAway.apply_symm_apply x')
  have hcomp : (s 1 r hr).comp (red r) = red 1 := AlgHom.ext fun _ => rfl
  let w : Pr r hr := ⟨(red r).comp x.val, by rw [← AlgHom.comp_assoc, hcomp, x.property]⟩
  have hyr : ((red r).comp y).comp j = w.val := by rw [AlgHom.comp_assoc, hy]
  refine ⟨w, rfl, funext fun k => ?_⟩
  exact (hEval r hr w ((red r).comp y) hyr k).trans
    (congrArg (red r) (heval x y hy k)).symm

end LocalDensityMass.BasedLattice
