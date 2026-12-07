import LocalDensityMass.Invariants.SmoothStageResidueChart
import LocalDensityMass.Invariants.EtaleFiniteResidueLift
import LocalDensityMass.LocalDensity.Dyadic.FirstResiduePoints
import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers

/-! Integral centres of the finite smooth-stage points. -/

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

/-- Every positive-depth point above the prescribed residue-field point
has an integral centre on the same terminal stage and in the same residue fibre. -/
theorem density_smoothStageFiniteResidueLift
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (z : letI : Algebra A κ := D.reduction.toAlgebra;
      (L.geometricDilatationStage D m).carrier →ₐ[A] κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := (L.geometricDilatationStage D m).carrier
    ∀ (r : ℕ) (hr : 0 < r) (w : B →ₐ[A] CongruenceRing D.uniformizer r),
      (D.densityFirstResidueAlgEquiv.toAlgHom.comp
        (D.densityQuotientReductionLE 1 r hr)).comp w = z →
        ∃ x : B →ₐ[A] A, (∀ t, D.reduction (x t) = z t) ∧
          (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ r} : Set A))).comp x = w := by
  let : Algebra A κ := D.reduction.toAlgebra
  intro B
  let q := D.densityFirstResidueAlgEquiv
  let z₁ := q.symm.toAlgHom.comp z
  obtain ⟨f, i, z', _, hz, he, _⟩ := L.density_smoothStageResidueChart D m hm z₁
  let I := Ideal.span ({D.uniformizer ^ 1} : Set A)
  have hPower (r : ℕ) :
      Ideal.span ({D.uniformizer ^ r} : Set A) = maximalIdeal A ^ r := by
    rw [D.uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  intro r hr w hw
  let J := Ideal.span ({D.uniformizer ^ r} : Set A)
  have hJI : J ≤ I := by
    rw [show J = maximalIdeal A ^ r from hPower r, show I = maximalIdeal A ^ 1 from hPower 1]
    exact Ideal.pow_le_pow_right hr
  have hw₁ : (Ideal.Quotient.factorₐ A hJI).comp w = z₁ := by
    apply AlgHom.ext
    intro t
    apply q.injective
    change q (((Ideal.Quotient.factorₐ A hJI).comp w) t) = q (q.symm (z t))
    exact (AlgHom.congr_fun hw t).trans (q.apply_symm_apply (z t)).symm
  obtain ⟨x, hx₁, hxr⟩ :=
    awayChart_liftFinitePoint f i he I (hPower 1) z₁ z' hz r hr J (hPower r) hJI w hw₁
  refine ⟨x, ?_, hxr⟩
  intro t
  calc
    D.reduction (x t) = q (Ideal.Quotient.mk I (x t)) :=
      (D.densityFirstResidueAlgEquiv_mk (x t)).symm
    _ = q (q.symm (z t)) := congrArg q (AlgHom.congr_fun hx₁ t)
    _ = z t := q.apply_symm_apply (z t)

end LocalDensityMass.BasedLattice
