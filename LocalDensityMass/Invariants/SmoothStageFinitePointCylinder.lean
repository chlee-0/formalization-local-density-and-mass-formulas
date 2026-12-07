import LocalDensityMass.Invariants.SmoothStageIntegralFiniteCoordinates

/-! The fibres of positive-depth reduction in the determinant chart. -/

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

/-- The inverse image of every positive-depth point on the residue
branch is the whole coordinate coset over its finite evaluation in the
same chart with unit transition determinant. -/
theorem density_smoothStageFinitePointCylinder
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
          ∃ E : {x : P // (red r).comp x.val = w.val} ≃
              {v : ULift.{u} (Fin d) → A // ∀ j, red r (v j) = (er r hr w).val j},
            ∀ x, (E x).val = (e x.val).val := by
  intro B d b J R red s P Pr
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, mixed⟩ :=
    L.density_smoothStageIntegralFiniteCoordinates D m hm z
  refine ⟨f, i, z', hf, hz, he, hb, e, er, heval, hEval, ?_⟩
  intro r hr w
  let C := {v : ULift.{u} (Fin d) → A // ∀ j, red 1 (v j) = z' (i (MvPolynomial.X j))}
  let sameReduction (v : ULift.{u} (Fin d) → A) := ∀ j, red r (v j) = (er r hr w).val j
  have hCyl (x : P) : (red r).comp x.val = w.val ↔ sameReduction (e x).val := by
    obtain ⟨u, hu, hcoord⟩ := mixed r hr x
    constructor
    · intro hx j
      have hw : u = w := Subtype.ext (hu.trans hx)
      exact (congrFun hcoord.symm j).trans (congrArg (fun t => (er r hr t).val j) hw)
    · intro hx
      have hw : er r hr u = er r hr w := Subtype.ext (hcoord.trans (funext hx))
      exact hu.symm.trans (congrArg Subtype.val ((er r hr).injective hw))
  let restrict := e.subtypeEquiv (q := fun v : C => sameReduction v.val) hCyl
  have hcomp : (s 1 r hr).comp (red r) = red 1 := AlgHom.ext fun _ => rfl
  let forget : {v : C // sameReduction v.val} ≃ {v : ULift.{u} (Fin d) → A // sameReduction v} :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, fun j =>
        (AlgHom.congr_fun hcomp (v.val j)).symm.trans
          ((congrArg (s 1 r hr) (v.property j)).trans ((er r hr w).property j))⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨restrict.trans forget, fun _ => rfl⟩

end LocalDensityMass.BasedLattice
