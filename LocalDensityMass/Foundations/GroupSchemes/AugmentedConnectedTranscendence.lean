import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedZeroDimensionalMap
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Algebra

/-! The finite algebra k[r], not a supplied algebraic-scalar certificate.
Only the SOURCE is reduced and preconnected. No perfection or finite type is needed. -/
noncomputable section
namespace LocalDensityMass.AugmentedConnectedTranscendence
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)]

/-- Finite adjoin and whole coordinate constancy recover every algebraic coefficient. -/
theorem algebraic_scalar (ε : R →ₐ[k] k) (r : R) (hr : IsAlgebraic k r) :
    r = algebraMap k R (ε r) := by
  let S := Algebra.adjoin k ({r} : Set R)
  letI : Module.Finite k S := Algebra.finite_adjoin_simple_of_isIntegral hr.isIntegral
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  letI : IsArtinianRing S := IsArtinianRing.of_finite k S
  letI : Nontrivial S := (ε.comp S.val).toRingHom.domain_nontrivial
  have hd : ringKrullDim S = 0 := ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  have h := ConnectedZeroDimensionalMap.algebra_factor hd ε S.val
  exact AlgHom.congr_fun h ⟨r,Algebra.self_mem_adjoin_singleton k r⟩

theorem algebraic_augmented_zero (ε : R →ₐ[k] k) (r : R)
    (hε : ε r = 0) (hr : IsAlgebraic k r) : r = 0 := by
  rw [algebraic_scalar ε r hr,hε,map_zero]

/-- Nonzero augmented coordinates are transcendental, without domain or smoothness premises. -/
theorem transcendental (ε : R →ₐ[k] k) (r : R) (hε : ε r = 0) (hr : r ≠ 0) :
    Transcendental k r := by
  intro h
  exact hr (algebraic_augmented_zero ε r hε h)

theorem aeval_injective (ε : R →ₐ[k] k) (r : R) (hε : ε r = 0) (hr : r ≠ 0) :
    Function.Injective (Polynomial.aeval r : Polynomial k →ₐ[k] R) :=
  transcendental_iff_injective.mp (transcendental ε r hε hr)

theorem relation (ε : R →ₐ[k] k) (r : R) (hε : ε r = 0)
    (P : Polynomial k) (hP : P ≠ 0) (h : Polynomial.aeval r P = 0) : r = 0 := by
  exact algebraic_augmented_zero ε r hε ⟨P,hP,h⟩

end LocalDensityMass.AugmentedConnectedTranscendence
