import LocalDensityMass.Foundations.LatticeTheory.NormedDyadicField
import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Rings of integers of finite extensions of the p-adic numbers, with
Gan–Yu's local density formula when the residue characteristic is odd. -/

noncomputable section

namespace LocalDensityMass.PadicFiniteExtension

open scoped NNReal

theorem charZero (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] :
    CharZero K :=
  charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
  [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- The spectral norm extends the usual p-adic norm to the given field. -/
@[instance_reducible]
def normedFieldStructure : NontriviallyNormedField K :=
  spectralNorm.nontriviallyNormedField ℚ_[p] K

@[instance_reducible]
def normedSpaceStructure :
    letI := normedFieldStructure p K
    NormedSpace ℚ_[p] K :=
  spectralNorm.normedSpace ℚ_[p] K

theorem ultrametric :
    letI := normedFieldStructure p K
    IsUltrametricDist K := by
  letI := normedFieldStructure p K
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (S' := K)
    (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := K))

theorem proper :
    letI := normedFieldStructure p K
    ProperSpace K := by
  letI := normedFieldStructure p K
  letI := normedSpaceStructure p K
  exact FiniteDimensional.proper ℚ_[p] K

theorem complete_field :
    letI := normedFieldStructure p K
    CompleteSpace K :=
  spectralNorm.completeSpace ℚ_[p] K

theorem norm_algebraMap (x : ℚ_[p]) :
    letI := normedFieldStructure p K
    ‖algebraMap ℚ_[p] K x‖ = ‖x‖ :=
  spectralNorm_extends x

theorem norm_two (hp : p ≠ 2) :
    letI := normedFieldStructure p K
    ‖(2 : K)‖ = 1 := by
  letI := normedFieldStructure p K
  have h := norm_algebraMap p K (2 : ℚ_[p])
  rw [map_ofNat] at h
  have hc : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
    intro hd
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd))
  have hnorm : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p := p)).mpr hc
  exact h.trans hnorm

/-- The valuation subring of elements of spectral norm at most one. -/
abbrev Integers : Subring K :=
  letI := normedFieldStructure p K
  letI := ultrametric p K
  NormedDyadicField.Integers K

abbrev Residue := IsLocalRing.ResidueField (Integers p K)

theorem integer_mem_iff (x : K) : x ∈ Integers p K ↔ spectralNorm ℚ_[p] K x ≤ 1 := by
  letI := normedFieldStructure p K
  letI := ultrametric p K
  exact NormedDyadicField.integer_mem_iff K x

theorem integer_facts :
    letI := normedFieldStructure p K
    CompleteSpace (Integers p K) ∧ IsDiscreteValuationRing (Integers p K) ∧
      Finite (Residue p K) := by
  letI := normedFieldStructure p K
  letI := ultrametric p K
  letI := proper p K
  exact NormedDyadicField.integer_facts K

theorem integer_fractionRing : IsFractionRing (Integers p K) K := by
  letI := normedFieldStructure p K
  letI := ultrametric p K
  infer_instance

@[instance_reducible]
def residueFintype : Fintype (Residue p K) := by
  letI := normedFieldStructure p K
  letI := ultrametric p K
  letI := proper p K
  exact NormedDyadicField.residueFintype K

/-- A generator of the maximal ideal of the ring of integers. -/
def uniformizer : Integers p K :=
  letI := (integer_facts p K).2.1
  (IsDiscreteValuationRing.exists_irreducible (Integers p K)).choose

theorem uniformizer_irreducible : Irreducible (uniformizer p K) := by
  letI := (integer_facts p K).2.1
  exact (IsDiscreteValuationRing.exists_irreducible (Integers p K)).choose_spec

theorem isUnit_two (hp : p ≠ 2) : IsUnit (2 : Integers p K) := by
  letI := normedFieldStructure p K
  letI := ultrametric p K
  by_contra hn
  have hlt := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hn
  change ‖(2 : K)‖₊ < 1 at hlt
  have hlt' : ‖(2 : K)‖ < 1 := by exact_mod_cast hlt
  rw [norm_two p K hp] at hlt'
  exact (lt_irrefl 1) hlt'

/-- Gan–Yu, Theorem 7.3, for a nondegenerate integral bilinear lattice over the
integers of any finite extension of the p-adic numbers, with p odd. -/
theorem exists_hasLocalDensity_eq_ganYu (hp : p ≠ 2) {n : ℕ}
    (L : BasedLattice (Integers p K) K n) :
    letI := (integer_facts p K).2.1
    letI := residueFintype p K
    ∃ J : LocalDensity.Odd.JordanBasis L (uniformizer p K),
      LocalDensity.HasLocalDensity (uniformizer p K) L.gram (Residue p K) J.ganYuDensity := by
  letI := (integer_facts p K).2.1
  letI := residueFintype p K
  exact LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu L (uniformizer p K)
    (uniformizer_irreducible p K) (isUnit_two p K hp)

end LocalDensityMass.PadicFiniteExtension
