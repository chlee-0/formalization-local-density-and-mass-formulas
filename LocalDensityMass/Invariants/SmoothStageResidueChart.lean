import LocalDensityMass.Invariants.EtaleResidueCylinders
import LocalDensityMass.Foundations.LatticeTheory.IntegralFixedCoefficients
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness

/-! The smooth-stage residue fibre and its congruence cylinders. -/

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

/-- Every specified first residue point on the terminal smooth stage
has an algebraic étale chart of the invariant rank. All congruence
cylinders use the same chart and its unit transition determinant. -/
theorem density_smoothStageResidueChart
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := (L.geometricDilatationStage D m).carrier
    let d := n * (n - 1) / 2
    let b := L.integralInvariantBasis D m hm
    let I := Ideal.span ({D.uniformizer ^ 1} : Set A)
    ∃ (f : B) (i : MvPolynomial (ULift.{u} (Fin d)) A →ₐ[A] Localization.Away f)
      (z' : Localization.Away f →ₐ[A] CongruenceRing D.uniformizer 1),
      z f ≠ 0 ∧ z'.comp (Algebra.algHom A B (Localization.Away f)) = z ∧
      (letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
        i.toAlgebra; Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A)
          (Localization.Away f)) ∧
      ∃ (e : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} ≃
          {v : ULift.{u} (Fin d) → A // ∀ j, Ideal.Quotient.mk I (v j) =
            z' (i (MvPolynomial.X j))}),
        (∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z})
          (y : Localization.Away f →ₐ[A] A),
          y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
          ∀ j, (e x).val j = y (i (MvPolynomial.X j))) ∧
        (∃ (ea : ULift.{u} (Fin d) ≃ Fin d)
          (c : Module.Basis (ULift.{u} (Fin d)) (Localization.Away f) Ω[Localization.Away f⁄A]),
          (∀ j, c j = KaehlerDifferential.D A (Localization.Away f) (i (MvPolynomial.X j))) ∧
          IsUnit (((awayChart_cotangentBasis b f).reindex ea.symm).det c)) ∧
        ∀ (r : ℕ), 0 < r →
          ∀ (x₀ : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z}),
            let J := Ideal.span ({D.uniformizer ^ r} : Set A)
            ∃ (er : {x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} //
                (Ideal.Quotient.mkₐ A J).comp x.val = (Ideal.Quotient.mkₐ A J).comp x₀.val} ≃
              {v : ULift.{u} (Fin d) → A // ∀ j, v j - (e x₀).val j ∈ J}),
              ∀ x, (er x).val = (e x.val).val := by
  intro B d b I
  let : Algebra.Smooth A B := L.geometricDilatationStage_smooth_of_initial_le D m hm
  have hPower (r : ℕ) :
      Ideal.span ({D.uniformizer ^ r} : Set A) = maximalIdeal A ^ r := by
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨f, i, z', hf, hz, he, ⟨e, heval⟩, hb⟩ :=
    smoothEtaleResidueChart_of_basis b I (hPower 1) z
  refine ⟨f, i, z', hf, hz, he, e, heval, hb, ?_⟩
  intro r hr x₀ J
  have he' : letI : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) :=
      i.toAlgebra; Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin d)) A)
        (Localization.Away f) := by
    let : Algebra (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := i.toAlgebra
    let : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) A) (Localization.Away f) := he
    infer_instance
  let er := awayChart_depthCylinderEquiv f i he' I (hPower 1) z z' hz
    e heval r hr J (hPower r) x₀
  exact ⟨er, fun _ => rfl⟩

end LocalDensityMass.BasedLattice
