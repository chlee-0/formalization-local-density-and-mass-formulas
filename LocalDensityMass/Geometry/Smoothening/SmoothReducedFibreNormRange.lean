import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedFibreNormRange
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.Flat

/-! The norm range for a smooth A-algebra R with no domain hypothesis.
Mathlib's `Algebra.Smooth.flat` gives flatness. The special fibre R/(π)
is identified with κ ⊗_A R, which is smooth over the finite field κ and
therefore reduced by `SmoothFieldReduced.reduced`. Both range formulas apply
at the terminal stage. The pairing range requires flatness alone and holds
at every stage. -/
noncomputable section
open TensorProduct
universe u
namespace LocalDensityMass.BasedLattice

section SmoothWrapper
variable {A F κ R : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) [CommRing R] [Algebra A R]

/-- The special fibre of a smooth A-algebra is reduced. It is identified with
κ ⊗_A R through A/(π) ≅ κ and the quotient-tensor isomorphism. -/
theorem smooth_reducedFibre [Algebra.Smooth A R] :
    IsReduced (R ⧸ Ideal.span ({algebraMap A R D.uniformizer} : Set R)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let I : Ideal A := Ideal.span ({D.uniformizer} : Set A)
  have hI : I.map (algebraMap A R) = Ideal.span ({algebraMap A R D.uniformizer} : Set R) := by
    simp [I, Ideal.map_span]
  have hker : RingHom.ker (Algebra.ofId A κ) = I := by
    rw [show I = RingHom.ker D.reduction from D.reduction_kernel.symm]
    ext a
    simp only [RingHom.mem_ker, Algebra.ofId_apply]
    rfl
  have hsurj : Function.Surjective (Algebra.ofId A κ) := by
    intro y
    obtain ⟨a, ha⟩ := D.reduction_surjective y
    exact ⟨a, ha⟩
  let e0 : (A ⧸ I) ≃ₐ[A] κ :=
    (Ideal.quotientEquivAlgOfEq A hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let e1 : (R ⧸ I.map (algebraMap A R)) ≃+* R ⊗[A] (A ⧸ I) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).toRingEquiv
  let e2 : R ⊗[A] (A ⧸ I) ≃+* (A ⧸ I) ⊗[A] R :=
    (Algebra.TensorProduct.comm A R (A ⧸ I)).toRingEquiv
  let e3 : (A ⧸ I) ⊗[A] R ≃+* κ ⊗[A] R :=
    (Algebra.TensorProduct.congr e0 (AlgEquiv.refl : R ≃ₐ[A] R)).toRingEquiv
  let e : (R ⧸ I.map (algebraMap A R)) ≃+* κ ⊗[A] R := e1.trans (e2.trans e3)
  haveI : Algebra.Smooth κ (κ ⊗[A] R) := inferInstance
  haveI : IsReduced (κ ⊗[A] R) := SmoothFieldReduced.reduced (K := κ) (R := κ ⊗[A] R)
  have hred : IsReduced (R ⧸ I.map (algebraMap A R)) :=
    isReduced_of_injective e e.injective
  rw [hI] at hred
  exact hred

/-- Domain-free norm range for a smooth A-algebra, with no caller certificate. -/
theorem smooth_normRange_iff [Algebra.Smooth A R] (i : ℕ) (x : Fin n → R) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := R) (L.normLattice D.uniformizer i)) ↔
      (∀ y, algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x y) ∧
        2 * algebraMap A R D.uniformizer ^ i ∣ L.scalarGram R x x :=
  L.reducedFibre_normRange_iff D (smooth_reducedFibre D) i x
end SmoothWrapper

section SourceStage
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- At every stage, flatness alone gives the pairing range. -/
theorem geometricDilatationStage_pairingRange_iff (m i : ℕ)
    (x : Fin n → (L.geometricDilatationStage D m).carrier) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
        (L.pairingLattice D.uniformizer i)) ↔
      ∀ y, algebraMap A (L.geometricDilatationStage D m).carrier D.uniformizer ^ i ∣
        L.scalarGram (L.geometricDilatationStage D m).carrier x y := by
  letI := L.geometricDilatationStage_moduleFlat D m
  exact L.scalarGram_pairing_range_of_flat D.uniformizer i x

/-- At the numerically terminal stage, smoothness gives the whole
norm range with no caller flat/reduced/injectivity certificate. -/
theorem geometricDilatationStage_normRange_iff (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (x : Fin n → (L.geometricDilatationStage D m).carrier) :
    x ∈ LinearMap.range (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
        (L.normLattice D.uniformizer i)) ↔
      (∀ y, algebraMap A (L.geometricDilatationStage D m).carrier D.uniformizer ^ i ∣
          L.scalarGram (L.geometricDilatationStage D m).carrier x y) ∧
        2 * algebraMap A (L.geometricDilatationStage D m).carrier D.uniformizer ^ i ∣
          L.scalarGram (L.geometricDilatationStage D m).carrier x x := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact L.smooth_normRange_iff D i x
end SourceStage
end LocalDensityMass.BasedLattice
