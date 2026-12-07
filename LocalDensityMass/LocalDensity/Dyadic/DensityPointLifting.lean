import LocalDensityMass.Foundations.FlatDescent.WholeRhoTensor

/-! Positive-level reduction and formal-smooth point lifts for density counting.
No section of the nonflat coefficient-ring reduction is assumed. -/
noncomputable section
namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
namespace DyadicBase
variable (D : DyadicBase A κ)

/-- The A-algebra map between two consecutive congruence rings. -/
def densityQuotientReduction (r : ℕ) :
    CongruenceRing D.uniformizer (r+1) →ₐ[A] CongruenceRing D.uniformizer r :=
  Ideal.Quotient.factorₐ A (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow D.uniformizer (Nat.le_succ r)))

@[simp]
theorem density_quotientReduction_mk (r : ℕ) (a : A) :
    D.densityQuotientReduction r
      (Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ (r+1)}) a) =
      Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) a := rfl

/-- Every lower-level coefficient has an integral representative. -/
theorem density_quotientReduction_surjective (r : ℕ) :
    Function.Surjective (D.densityQuotientReduction r) := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ (r+1)}) a,rfl⟩

/-- The whole reduction kernel is square-zero at every positive level. -/
theorem density_quotientReduction_kernel_sq_zero (r : ℕ) (hr : 0 < r) :
    (RingHom.ker (D.densityQuotientReduction r).toRingHom) ^ 2 = ⊥ := by
  apply le_antisymm ?_ bot_le
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change x * y = 0
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change D.densityQuotientReduction r (Ideal.Quotient.mk _ a) = 0 at hx
  change D.densityQuotientReduction r (Ideal.Quotient.mk _ b) = 0 at hy
  rw [D.density_quotientReduction_mk r a] at hx
  rw [D.density_quotientReduction_mk r b] at hy
  have ha : D.uniformizer ^ r ∣ a :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hb : D.uniformizer ^ r ∣ b :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  have hrr : r+1 ≤ r+r := Nat.add_le_add_left (Nat.succ_le_of_lt hr) r
  have hab : D.uniformizer ^ (r+1) ∣ a*b :=
    (pow_dvd_pow D.uniformizer hrr).trans (by simpa only [pow_add] using mul_dvd_mul ha hb)
  rw [←map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hab)
end DyadicBase

namespace BasedLattice
variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Cho fibre points lift through the same positive-level reduction.
The whole-fibre smoothness constructs the lift. No ring section or caller
smoothness, nilpotence, point-lift or model certificate is supplied. -/
theorem density_Point_reduction_surjective (r : ℕ) (hr : 0 < r) :
    Function.Surjective
      (fun f : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer (r+1) =>
        (D.densityQuotientReduction r).comp f) := by
  letI : Algebra.Smooth A (L.wholeRhoFibreRing D) := L.wholeRhoFibre_smooth D
  have hnil : IsNilpotent (RingHom.ker (D.densityQuotientReduction r).toRingHom) :=
    ⟨2,D.density_quotientReduction_kernel_sq_zero r hr⟩
  intro f
  let g := Algebra.FormallySmooth.liftOfSurjective f (D.densityQuotientReduction r)
    (D.density_quotientReduction_surjective r) hnil
  refine ⟨g,?_⟩
  ext b
  exact Algebra.FormallySmooth.liftOfSurjective_apply f (D.densityQuotientReduction r)
    (D.density_quotientReduction_surjective r) hnil b
end BasedLattice
end LocalDensityMass
