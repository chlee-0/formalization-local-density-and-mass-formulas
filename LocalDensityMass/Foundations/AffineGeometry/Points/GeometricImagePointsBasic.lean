import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Index

/-! Finite-type geometric points lift from entire prime-space images.
The equality retained is of full algebra maps, not component labels. No
reducedness, smoothness or finite-type hypothesis on the receiving base is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.GeometricImagePoint
universe u
variable {K : Type u} [Field K]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

/-- The prime kernel of an entire geometric algebra point. -/
def prime (ε : R →ₐ[K] K) : PrimeSpectrum R :=
  ⟨RingHom.ker ε.toRingHom, RingHom.ker_isPrime ε.toRingHom⟩

variable [IsAlgClosed K] [Algebra.FiniteType K S]

/-- A prime over the whole point kernel constructs a lift of every coefficient. -/
theorem exists_lift_of_prime (φ : R →ₐ[K] S) (ε : R →ₐ[K] K)
    (q : PrimeSpectrum S) (hq : PrimeSpectrum.comap φ.toRingHom q = prime ε) :
    ∃ ψ : S →ₐ[K] K, ψ.comp φ = ε := by
  obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  letI : M.IsMaximal := hM
  let T := S ⧸ M
  letI : Field T := Ideal.Quotient.field M
  letI : Module.Finite K T := finite_of_finite_type_of_isJacobsonRing K T
  let τ : T →ₐ[K] K := IsAlgClosed.lift
  let ψ : S →ₐ[K] K := τ.comp (Ideal.Quotient.mkₐ K M)
  refine ⟨ψ, ?_⟩
  ext r
  have hker : r - algebraMap K R (ε r) ∈ (prime ε).asIdeal := by
    change ε (r - algebraMap K R (ε r)) = 0
    rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hqmem : φ (r - algebraMap K R (ε r)) ∈ q.asIdeal := by
    change r - algebraMap K R (ε r) ∈ (PrimeSpectrum.comap φ.toRingHom q).asIdeal
    rw [hq]
    exact hker
  have hz : ψ (φ (r - algebraMap K R (ε r))) = 0 := by
    change τ (Ideal.Quotient.mk M (φ (r - algebraMap K R (ε r)))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hqM hqmem), map_zero]
  rw [map_sub, φ.commutes, map_sub, ψ.commutes, sub_eq_zero] at hz
  exact hz

/-- Whole geometric point membership in the prime-space image is exactly point lifting. -/
theorem image_iff_lift (φ : R →ₐ[K] S) (ε : R →ₐ[K] K) :
    prime ε ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) ↔
      ∃ ψ : S →ₐ[K] K, ψ.comp φ = ε := by
  constructor
  · rintro ⟨q, hq⟩
    exact exists_lift_of_prime φ ε q hq
  · rintro ⟨ψ, hψ⟩
    refine ⟨prime ψ, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap φ.toRingHom (RingHom.ker ψ.toRingHom) = RingHom.ker ε.toRingHom
    ext r
    change ψ (φ r) = 0 ↔ ε r = 0
    rw [← AlgHom.comp_apply, hψ]

end LocalDensityMass.GeometricImagePoint
