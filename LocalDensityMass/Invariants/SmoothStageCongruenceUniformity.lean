import LocalDensityMass.Invariants.SmoothStageIntegralFiniteCoordinates
import Mathlib.Topology.UniformSpace.Equiv

/-! The congruence uniformity of the determinant chart. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section07

/-- The initial uniformity for reduction maps with discrete receiving spaces. -/
@[instance_reducible]
def reductionUniformSpace {P I : Type*} {R : I → Type*} (red : ∀ r, P → R r) :
    UniformSpace P :=
  ⨅ r, UniformSpace.comap (red r) ⊥

/-- An equivalence preserving and reflecting each reduction kernel is a
uniform equivalence for the initial uniformities of the reductions. -/
def reductionUniformEquiv {P C I : Type*} {R S : I → Type*}
    (red : ∀ r, P → R r) (coord : ∀ r, C → S r) (e : P ≃ C)
    (h : ∀ r x y, red r x = red r y ↔ coord r (e x) = coord r (e y)) :
    @UniformEquiv P C (reductionUniformSpace red) (reductionUniformSpace coord) := by
  let : UniformSpace P := reductionUniformSpace red
  let : UniformSpace C := reductionUniformSpace coord
  apply e.toUniformEquivOfIsUniformInducing
  rw [isUniformInducing_iff_uniformSpace]
  change (reductionUniformSpace coord).comap e = reductionUniformSpace red
  simp only [reductionUniformSpace, UniformSpace.comap_iInf]
  apply congrArg iInf
  funext r
  apply UniformSpace.ext
  simp only [uniformity_comap, bot_uniformity, Filter.comap_principal]
  congr 1
  ext p
  exact (h r p.1 p.2).symm

end LocalDensityMass.Manuscript.Section07

open IsLocalRing
open LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- The same étale chart that supplies the unit cotangent determinant
preserves and reflects congruence at every positive depth. Its integral
evaluation is a uniform equivalence for the two reduction uniformities. -/
theorem density_smoothStageCongruenceUniformEquiv
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let b := L.integralInvariantBasis D m hm
    let J (r : ℕ) := Ideal.span ({D.uniformizer ^ r} : Set A)
    let R := CongruenceRing D.uniformizer
    let red (r : ℕ) : A →ₐ[A] R r := Ideal.Quotient.mkₐ A (J r)
    let P := {x : B →ₐ[A] A // (red 1).comp x = z}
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
      let uP := reductionUniformSpace
        (fun r : {r : ℕ // 0 < r} => fun x : P => (red r.val).comp x.val)
      let uC := reductionUniformSpace
        (fun r : {r : ℕ // 0 < r} => fun v : C => fun j => red r.val (v.val j))
      ∃ E : @UniformEquiv P C uP uC,
        (∀ (x : P) (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (E.toEquiv x).val j = y (i (MvPolynomial.X j))) ∧
        ∀ (r : ℕ), 0 < r → ∀ x y : P,
          (red r).comp x.val = (red r).comp y.val ↔
            ∀ j, red r ((E.toEquiv x).val j) = red r ((E.toEquiv y).val j) := by
  intro B d b J R red P
  obtain ⟨f, i, z', hf, hz, he, hb, e, er, heval, _, mixed⟩ :=
    L.density_smoothStageIntegralFiniteCoordinates D m hm z
  refine ⟨f, i, z', hf, hz, he, hb, ?_⟩
  intro C uP uC
  have hCong (r : ℕ) (hr : 0 < r) (x y : P) :
      (red r).comp x.val = (red r).comp y.val ↔
        (fun j => red r ((e x).val j)) = fun j => red r ((e y).val j) := by
    obtain ⟨w, hw, hc⟩ := mixed r hr x
    obtain ⟨v, hv, hd⟩ := mixed r hr y
    constructor
    · intro h
      have hEq : w = v := Subtype.ext (hw.trans (h.trans hv.symm))
      exact hc.symm.trans (hEq ▸ hd)
    · intro h
      have hEq : w = v := (er r hr).injective (Subtype.ext (hc.trans (h.trans hd.symm)))
      exact hw.symm.trans ((congrArg Subtype.val hEq).trans hv)
  let E : @UniformEquiv P C uP uC :=
    reductionUniformEquiv
      (fun r : {r : ℕ // 0 < r} => fun x : P => (red r.val).comp x.val)
      (fun r : {r : ℕ // 0 < r} => fun v : C => fun j => red r.val (v.val j)) e
      (fun r => hCong r.val r.property)
  refine ⟨E, heval, ?_⟩
  intro r hr x y
  exact (hCong r hr x y).trans funext_iff

end LocalDensityMass.BasedLattice
