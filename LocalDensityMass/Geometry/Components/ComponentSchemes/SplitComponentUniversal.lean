import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteComponentIdempotents
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! Unique factorization to split finite algebras through same geometric
component idempotents. No reducedness or factorization certificate. -/
noncomputable section
open TopologicalSpace Topology
namespace LocalDensityMass.SplitComponentUniversal
universe u
variable {K R X J : Type u} [Field K] [CommRing R] [Algebra K R]
  [TopologicalSpace X] [Finite (ConnectedComponents X)] [Fintype J]
variable (e : X ≃ₜ PrimeSpectrum R)

/-- Old class of every base ring prime. -/
def primeClass (p : PrimeSpectrum R) : ConnectedComponents X := e.symm p

omit [Finite (ConnectedComponents X)] in
theorem primeClass_continuous : Continuous (primeClass e) :=
  ConnectedComponents.continuous_coe.comp e.symm.continuous

omit [Finite (ConnectedComponents X)] in
theorem primeClass_surjective : Function.Surjective (primeClass e) :=
  ConnectedComponents.surjective_coe.comp e.symm.surjective

/-- Full idempotent comparison for the old classes. -/
def comparison : (ConnectedComponents X → K) →ₐ[K] R := by
  letI := connectedComponents_discrete X
  letI := Fintype.ofFinite (ConnectedComponents X)
  exact FiniteComponentIdempotents.splitAlgebraMap (primeClass e) (primeClass_continuous e)

theorem comparison_injective : Function.Injective (comparison (K := K) e) := by
  letI := connectedComponents_discrete X
  letI := Fintype.ofFinite (ConnectedComponents X)
  exact FiniteComponentIdempotents.splitAlgebraMap_injective _ _ (primeClass_surjective e)

/-- All split target primes are the coefficient evaluations. -/
def targetPrimes : J ≃ PrimeSpectrum (J → K) :=
  Equiv.ofBijective (FiniteComponentIdempotents.splitPrimePoint (k := K))
    ⟨FiniteComponentIdempotents.splitPrimePoint_injective,
      FiniteComponentIdempotents.splitPrimePoint_surjective⟩

/-- The Spec map has a unique continuous component lift; target
Artinian/discrete topology follows from the finite product of fields. -/
def primeLift (φ : (J → K) →ₐ[K] R) : ConnectedComponents X → PrimeSpectrum (J → K) := by
  letI : IsArtinianRing (J → K) := IsArtinianRing.of_finite K (J → K)
  exact ((PrimeSpectrum.continuous_comap φ.toRingHom).comp e.continuous).connectedComponentsLift

omit [Finite (ConnectedComponents X)] in
/-- Prime values are preserved by the connected-component lift. -/
theorem primeLift_class (φ : (J → K) →ₐ[K] R) (p : PrimeSpectrum R) :
    primeLift e φ (primeClass e p) = PrimeSpectrum.comap φ.toRingHom p := by
  change PrimeSpectrum.comap φ.toRingHom (e (e.symm p)) = _
  rw [e.apply_symm_apply]

/-- Target coefficient chosen by the entire Spec map. -/
def targetClass (φ : (J → K) →ₐ[K] R) (c : ConnectedComponents X) : J :=
  (targetPrimes (K := K) (J := J)).symm (primeLift e φ c)

omit [Finite (ConnectedComponents X)] in
theorem targetClass_prime (φ : (J → K) →ₐ[K] R) (p : PrimeSpectrum R) :
    FiniteComponentIdempotents.splitPrimePoint (k := K) (targetClass e φ (primeClass e p)) =
      PrimeSpectrum.comap φ.toRingHom p := by
  change (targetPrimes (K := K) (J := J)) ((targetPrimes (K := K) (J := J)).symm _) = _
  rw [Equiv.apply_symm_apply, primeLift_class]

/-- Every split target map has a real coefficient factor, retaining all values. -/
def factor (φ : (J → K) →ₐ[K] R) : (J → K) →ₐ[K] (ConnectedComponents X → K) where
  toFun f c := f (targetClass e φ c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Entire map factorization follows from idempotent basic opens;
it is not reduced-point detection and includes zero rings/empty products. -/
theorem comparison_factor (φ : (J → K) →ₐ[K] R) :
    (comparison e).comp (factor e φ) = φ := by
  classical
  letI := connectedComponents_discrete X
  letI := Fintype.ofFinite (ConnectedComponents X)
  have hs (j : J) : comparison e (factor e φ (Pi.single j 1)) = φ (Pi.single j 1) := by
    have hi : IsIdempotentElem (Pi.single j 1 : J → K) := by
      ext d
      simp only [Pi.mul_apply, Pi.single_apply]
      split_ifs <;> simp
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem
      ((hi.map (factor e φ)).map (comparison e)) (hi.map φ)
    ext p
    change comparison e (factor e φ (Pi.single j 1)) ∉ p.asIdeal ↔ φ (Pi.single j 1) ∉ p.asIdeal
    have hm : φ (Pi.single j 1) ∈ p.asIdeal ↔
        factor e φ (Pi.single j 1) (primeClass e p) = 0 := by
      change (Pi.single j 1 : J → K) ∈ (PrimeSpectrum.comap φ.toRingHom p).asIdeal ↔ _
      rw [← targetClass_prime e φ p]
      change (Pi.single j (1 : K) : J → K) (targetClass e φ (primeClass e p)) ∈ (⊥ : Ideal K) ↔ _
      rw [Ideal.mem_bot]
      rfl
    change FiniteComponentIdempotents.splitAlgebraMap (primeClass e) (primeClass_continuous e)
      (factor e φ (Pi.single j 1)) ∉ p.asIdeal ↔ _
    rw [FiniteComponentIdempotents.splitAlgebraMap_mem_prime, hm]
  apply AlgHom.ext
  intro f
  have hf : f = ∑ j, algebraMap K (J → K) (f j) * Pi.single j 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hf]
  simp only [AlgHom.comp_apply, map_sum, map_mul, AlgHom.commutes]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs j]

/-- The full comparison injection makes that factor unique on all values. -/
theorem factor_unique (φ : (J → K) →ₐ[K] R)
    (ψ : (J → K) →ₐ[K] (ConnectedComponents X → K))
    (h : (comparison e).comp ψ = φ) : ψ = factor e φ := by
  apply AlgHom.ext
  intro f
  apply comparison_injective e
  exact (AlgHom.congr_fun h f).trans (AlgHom.congr_fun (comparison_factor e φ) f).symm

theorem existsUnique_factor (φ : (J → K) →ₐ[K] R) :
    ∃! ψ : (J → K) →ₐ[K] (ConnectedComponents X → K), (comparison e).comp ψ = φ :=
  ⟨factor e φ, comparison_factor e φ, fun ψ h => factor_unique e φ ψ h⟩

end LocalDensityMass.SplitComponentUniversal

