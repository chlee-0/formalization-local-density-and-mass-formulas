import LocalDensityMass.Invariants.SmoothStageCylinderScaling
import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity

/-! The congruence uniformity of the centered cylinder parametrization. -/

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

/-- The centered parametrization of the whole point cylinder is a
uniform equivalence for the positive-depth reductions. -/
theorem density_smoothStageCylinderUniformEquiv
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
        ∀ (r : ℕ) (hr : 0 < r) (w : Pr r hr),
          let Fibre := {x : P // (red r).comp x.val = w.val}
          let pos := {a : ℕ // 0 < a}
          let parRed (a : pos) (v : ULift.{u} (Fin d) → A) := fun j => red a.val (v j)
          let ptRed (k : pos) (x : Fibre) := (red k.val).comp x.val.val
          letI : UniformSpace (ULift.{u} (Fin d) → A) := reductionUniformSpace parRed
          letI : UniformSpace Fibre := reductionUniformSpace ptRed
          ∀ x : Fibre,
            ∃ N : @UniformEquiv (ULift.{u} (Fin d) → A) Fibre
                (reductionUniformSpace parRed) (reductionUniformSpace ptRed),
              N.toEquiv 0 = x ∧
              (∀ v j, (e (N.toEquiv v).val).val j =
                (e x.val).val j + D.uniformizer ^ r * v j) ∧
              ∀ (a : ℕ) (v t : ULift.{u} (Fin d) → A),
                (red (r + a)).comp (N.toEquiv v).val.val =
                    (red (r + a)).comp (N.toEquiv t).val.val ↔
                  ∀ j, red a (v j) = red a (t j) := by
  intro B d b J R red s P Pr
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, scaling⟩ :=
    L.density_smoothStageCylinderScaling D m hm z
  refine ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, ?_⟩
  intro r hr w Fibre pos parRed ptRed x
  obtain ⟨N, hzero, hcoord, hscaled⟩ := scaling r hr w x
  have hJ (k : ℕ) : J k = maximalIdeal A ^ k := by
    change Ideal.span ({D.uniformizer ^ k} : Set A) = maximalIdeal A ^ k
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hUnramified : letI := i.toAlgebra
      Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := by
    let : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := i.toAlgebra
    let : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := he
    infer_instance
  have hpoints (a : ℕ) (v t : ULift.{u} (Fin d) → A) :
      (red (r + a)).comp (N v).val.val = (red (r + a)).comp (N t).val.val ↔
        ∀ j, red a (v j) = red a (t j) :=
    (awayChart_depth_eq_iff f i hUnramified (J 1) (hJ 1) z z' hz (fun y => (e y).val)
      heval (r + a) (by omega) (J (r + a)) (hJ (r + a)) (N v).val (N t).val).trans (hscaled a v t)
  let shift (a : pos) : pos := ⟨r + a.val, by omega⟩
  let shifted (a : pos) := ptRed (shift a)
  have hU : reductionUniformSpace shifted = reductionUniformSpace ptRed := by
    unfold reductionUniformSpace
    refine le_antisymm (le_iInf fun k => ?_) (le_iInf fun a => ?_)
    · refine (iInf_le _ k).trans ?_
      have hk : k.val ≤ (shift k).val := Nat.le_add_left _ _
      let factor (v : B →ₐ[A] R (shift k).val) := (s k.val (shift k).val hk).comp v
      have hfactor : ptRed k = factor ∘ shifted k := by
        funext y
        apply AlgHom.ext
        intro v
        rfl
      rw [hfactor, UniformSpace.comap_comap]
      exact UniformSpace.comap_monotone bot_le
    · exact iInf_le _ (shift a)
  rw [← hU]
  let E := reductionUniformEquiv parRed shifted N (fun a v t =>
    (funext_iff.trans (hpoints a.val v t).symm))
  exact ⟨E, hzero, hcoord, hpoints⟩

end LocalDensityMass.BasedLattice
