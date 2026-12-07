import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroPoints
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The lift of the affine scheme map in Conrad B.2.6, using the extended ideal. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R C : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing C] [Algebra A C] (J : Ideal A)

/-- The ideal of definition on an affine `A`-test. -/
abbrev extendedIdeal : Ideal C := J.map (algebraMap A C)

/-- The coordinate ring of the special fibre of an affine test. -/
abbrev Fibre (J : Ideal A) (C : Type*) [CommRing C] [Algebra A C] := (A ⧸ J) ⊗[A] C

/-- The scalar reduction of an affine algebra. -/
def reduceAlg : C →ₐ[A] Fibre J C := Algebra.TensorProduct.includeRight

theorem extendedIdeal_sq (hJ : J ^ 2 = ⊥) : (extendedIdeal (C := C) J) ^ 2 = ⊥ := by
  simp only [extendedIdeal, ← Ideal.map_pow, hJ, Ideal.map_bot]

/-- Mathlib's quotient comparison, with the outer scalars restricted to `A`. -/
def fibreQuotient : Fibre J C ≃ₐ[A] C ⧸ extendedIdeal J :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J).symm.restrictScalars A

@[simp] theorem fibreQuotient_reduceAlg (c : C) :
    fibreQuotient J (reduceAlg J c) = Ideal.Quotient.mk (extendedIdeal J) c := by
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J).symm_apply_apply
    (Ideal.Quotient.mk (extendedIdeal J) c)

theorem reduceAlg_surjective : Function.Surjective (reduceAlg (C := C) J) := by
  intro x
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (fibreQuotient J x)
  exact ⟨c, (fibreQuotient J).injective ((fibreQuotient_reduceAlg J c).trans hc)⟩

theorem ker_reduceAlg : RingHom.ker (reduceAlg (C := C) J).toRingHom = extendedIdeal J := by
  ext c
  change reduceAlg J c = 0 ↔ _
  rw [← (fibreQuotient J).injective.eq_iff, map_zero, fibreQuotient_reduceAlg,
    Ideal.Quotient.eq_zero_iff_mem]

/-- In the base-scalars, the scheme map underlying the special-fibre homomorphism. -/
def specialMap {B : Type*} [CommRing B] [HopfAlgebra A B]
    (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) : R →ₐ[A] Fibre J B :=
  (f₀.toAlgHom.restrictScalars A).comp (reduceAlg J)

/-- Formally smooth lifting of the scheme map underlying `f₀`. -/
theorem exists_schemeLift {B : Type*} [CommRing B] [HopfAlgebra A B] [Algebra.FormallySmooth A R]
    (hJ : J ^ 2 = ⊥) (f₀ : Fibre J R →ₐc[A ⧸ J] Fibre J B) :
    ∃ f : Points A R B, AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀) := by
  have hnil : IsNilpotent (RingHom.ker (reduceAlg (C := B) J).toRingHom) :=
    ⟨2, by simp only [ker_reduceAlg, extendedIdeal_sq J hJ]; rfl⟩
  let q : B →ₐ[A] Fibre J B := reduceAlg J
  have hq : Function.Surjective q := reduceAlg_surjective J
  let f := Algebra.FormallySmooth.liftOfSurjective (specialMap J f₀) q hq hnil
  have hf : q.comp f = specialMap J f₀ :=
    Algebra.FormallySmooth.comp_liftOfSurjective (specialMap J f₀) q hq hnil
  exact ⟨toConv f, (AlgHom.mapValue_apply q (toConv f)).trans (congrArg toConv hf)⟩

end
end LocalDensityMass.Foundations.ConradB35
