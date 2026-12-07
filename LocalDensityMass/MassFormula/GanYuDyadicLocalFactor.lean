import LocalDensityMass.MassFormula.GanYuCoefficientFibres

/-! The density conversion for the polynomial coefficients of the same lattice. -/

noncomputable section

open Filter Topology

namespace LocalDensityMass.MassFormula

open LocalDensityMass.Hanke.DVR (q)
open IsDiscreteValuationRing (addVal)

variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  [Fintype (IsLocalRing.ResidueField A)] [Field F] [Algebra A F] [IsFractionRing A F]
  {n : ℕ}

/-- The half-normalized polynomial limit on the lattice.
The extra factor is the residue-field cardinal raised to the valuation of two
times the number of strict upper coordinates. -/
theorem tendsto_ganYuCoefficientCount_dyadic (L : BasedLattice A F n) (π : A)
    (hπ : Irreducible π) {β : ℝ}
    (hβ : LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) β) :
    Tendsto (fun k : ℕ =>
      (1 / 2 : ℝ) * (Fintype.card (IsLocalRing.ResidueField A) : ℝ) ^
        (-((k * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        (ganYuCoefficientCount π L.gram k : ℝ)) atTop
      (𝓝 ((q A : ℝ) ^ ((addVal A (2 : A)).toNat * (n * (n - 1) / 2)) * β)) := by
  have hdet : L.gram.det ≠ 0 := by
    intro h
    apply L.generic_det_ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  obtain ⟨s, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (mul_ne_zero two_ne_zero hdet) hπ
  obtain ⟨e, v, hv⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (two_ne_zero : (2 : A) ≠ 0) hπ
  have he : (addVal A (2 : A)).toNat = e := by
    simp only [hv, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr v.isUnit, zero_add, hπ.addVal_pow,
      ENat.toNat_natCast]
  let c := (q A : ℝ) ^ (e * (n * (n - 1) / 2))
  unfold LocalDensity.HasLocalDensity at hβ
  rw [he]
  apply (hβ.const_mul c).congr'
  filter_upwards [eventually_ge_atTop (2 * (s + e))] with k hk
  change c * LocalDensity.densitySequence π L.gram (IsLocalRing.ResidueField A) k = _
  rw [ganYuCoefficientCount_eq_dyadic_factor L π hπ k e s u v hu hv hk]
  unfold c LocalDensity.densitySequence LocalDensity.unhalvedDensitySequence
  push_cast
  ring

end LocalDensityMass.MassFormula
