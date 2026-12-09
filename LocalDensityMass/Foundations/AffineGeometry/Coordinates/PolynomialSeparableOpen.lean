import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! A polynomial regular function detects separability after every
field specialization. Fixed resultant bounds tolerate derivative degree drops
and degree-zero monic polynomials. No nonempty source locus is asserted. -/
noncomputable section
open Polynomial
namespace LocalDensityMass.PolynomialSeparableOpen
variable {R S : Type*} [CommRing R] [CommRing S]
def separabilityElement (p : R[X]) : R := p.resultant p.derivative p.natDegree p.natDegree

theorem resultant_bound (p q : R[X]) (hp : p.Monic) (n : ℕ) (hq : q.natDegree ≤ n) :
    p.resultant q p.natDegree n = p.resultant q := by
  have h := Polynomial.resultant_add_right_deg p q p.natDegree q.natDegree (n-q.natDegree) le_rfl
  rw [Nat.add_sub_of_le hq,Polynomial.coeff_natDegree,hp.leadingCoeff,one_pow,one_mul] at h
  exact h

theorem element_map (p : R[X]) (hp : p.Monic) (φ : R →+* S) [Nontrivial S] :
    separabilityElement (p.map φ) = φ (separabilityElement p) := by
  unfold separabilityElement
  rw [hp.natDegree_map φ,Polynomial.derivative_map,Polynomial.resultant_map_map]

theorem element_ne_zero_iff {K : Type*} [Field K] (p : K[X]) (hp : p.Monic) :
    separabilityElement p ≠ 0 ↔ p.Separable := by
  unfold separabilityElement
  rw [resultant_bound p p.derivative hp p.natDegree ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _))]
  exact (isUnit_iff_ne_zero).symm.trans (Polynomial.isUnit_resultant_iff_isCoprime hp)

theorem map_element_ne_zero_iff {K : Type*} [Field K] (p : R[X]) (hp : p.Monic) (φ : R →+* K) :
    φ (separabilityElement p) ≠ 0 ↔ (p.map φ).Separable := by
  rw [← element_map p hp φ]
  exact element_ne_zero_iff _ (hp.map φ)
/-- The ordinary basic open is constructed, rather than supplied. -/
def locus (p : R[X]) : TopologicalSpace.Opens (PrimeSpectrum R) :=
  PrimeSpectrum.basicOpen (separabilityElement p)

theorem mem_locus_iff {K : Type*} [Field K] (p : R[X]) (hp : p.Monic) (φ : R →+* K) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum R) ∈ locus p ↔ (p.map φ).Separable := by
  change φ (separabilityElement p) ≠ 0 ↔ _
  exact map_element_ne_zero_iff p hp φ

/-- One product handles a finite family, including an empty family. -/
theorem family_element_ne_zero_iff {I : Type*} (s : Finset I) (p : I → R[X])
    (hp : ∀ i ∈ s, (p i).Monic) {K : Type*} [Field K] (φ : R →+* K) :
    φ (∏ i ∈ s, separabilityElement (p i)) ≠ 0 ↔ ∀ i ∈ s, ((p i).map φ).Separable := by
  rw [map_prod,Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i hi => map_element_ne_zero_iff (p i) (hp i hi) φ
end LocalDensityMass.PolynomialSeparableOpen
