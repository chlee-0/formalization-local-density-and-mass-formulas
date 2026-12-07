import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRelations
import LocalDensityMass.Foundations.LatticeTheory.ModularIteration
import LocalDensityMass.Lattice.JordanGrouping

/-! The valuation exclusion in `prop:beta-all-relations`. The scale bound and
rescaling cutoff follow from the integral Jordan assembly (manuscript lines
2270–2281). -/
noncomputable section

namespace LocalDensityMass.BasedLattice

section NormScale
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The additive norm group lies in the pairing scale ideal. -/
theorem normGroup_le_scaleIdeal (S : Submodule A (Fin n → A)) :
    ∀ g ∈ L.normGroup S, g ∈ L.scaleIdeal S := by
  intro g hg
  exact L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S hg)

end NormScale

variable {A F κ : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Above the largest block scale, the pairing lattice has the source
scale bound, with the Jordan and modular assembly bounds identified internally. -/
theorem pairingLattice_scaleIdeal_le_of_scaleBound (i : ℕ)
    (hi : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤ i) :
    L.scaleIdeal (L.pairingLattice D.uniformizer i) ≤
      Ideal.span {D.uniformizer ^ (2*i -
        L.jordanScaleBound D.uniformizer D.uniformizer_irreducible)} := by
  rw [L.jordanScaleBound_eq_modularScaleBound]
  exact ((L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible).pairingScale_above_largest D.uniformizer_irreducible.ne_zero (i := i) (by simpa only [modularScaleBound, FiniteModularAssembly.largestScale] using hi)).le

/-- In the top range every norm-group element has one more factor of π
than the excluded valuation. The exponent inequality is derived from the range. -/
theorem normGroup_pairingLattice_dvd_of_top (j : ℕ)
    (hj : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex ≤ j+1) :
    ∀ g ∈ L.normGroup (L.pairingLattice D.uniformizer (j+1)),
      D.uniformizer ^ (D.ramificationIndex+j+1) ∣ g := by
  intro g hg
  have hi : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤ j+1 := by
    rw [← L.jordanScaleBound_eq_modularScaleBound]
    omega
  have hs := L.pairingLattice_scaleIdeal_le_of_scaleBound D (j+1) hi
    (L.normGroup_le_scaleIdeal _ g hg)
  have hd := Ideal.mem_span_singleton.mp hs
  exact dvd_trans (pow_dvd_pow D.uniformizer (by omega)) hd

/-- The source low-range ℓ_j=0 argument and high-range scale argument exclude
valuation e+(j+1)-1 for the same norm group of A_(j+1). -/
theorem normGroup_valuation_ne_of_not_rescaling (j : ℕ)
    (hJ : j ∉ L.rescalingIndices D) :
    ∀ g ∈ L.normGroup (L.pairingLattice D.uniformizer (j+1)),
      IsDiscreteValuationRing.addVal A g ≠
        ((D.ramificationIndex+(j+1)-1 : ℕ) : ℕ∞) := by
  intro g hg hval
  by_cases hb : j+2 ≤ L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
      D.ramificationIndex
  · apply hJ
    rw [L.rescalingIndices_eq_filter_range]
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hb, g, hg, ?_⟩
    simpa only [show D.ramificationIndex+(j+1)-1 = D.ramificationIndex+j by omega]
      using hval
  · have hj : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
        D.ramificationIndex ≤ j+1 := by omega
    have hd := L.normGroup_pairingLattice_dvd_of_top D j hj g hg
    have hv := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    have hp : IsDiscreteValuationRing.addVal A
        (D.uniformizer ^ (D.ramificationIndex+j+1)) =
        ((D.ramificationIndex+j+1 : ℕ) : ℕ∞) :=
      IsDiscreteValuationRing.addVal_def _ (1 : Aˣ)
        D.uniformizer_irreducible _ (by simp)
    rw [hp, hval] at hv
    have hn : D.ramificationIndex+j+1 ≤ D.ramificationIndex+(j+1)-1 := by
      exact_mod_cast hv
    omega

/-- The finite filter cutoff, with its range bound proved internally. -/
theorem not_mem_rescalingIndices_iff (j : ℕ) :
    j ∉ L.rescalingIndices D ↔
      (j+2 ≤ L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
        D.ramificationIndex → ¬ L.RescalingCondition D j) := by
  constructor
  · intro hj _ hc
    exact hj ((L.mem_rescalingIndices D j).mpr hc)
  · intro h hj
    have hc := (L.mem_rescalingIndices D j).mp hj
    exact h (L.rescaling_index_bound D j hc) hc

end LocalDensityMass.BasedLattice
