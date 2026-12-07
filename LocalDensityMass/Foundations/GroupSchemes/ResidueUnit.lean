import LocalDensityMass.Foundations.GroupSchemes.SmallTarget
import LocalDensityMass.Foundations.FlatDescent.UnitScalarNaturality
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance residueUnitEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A

private theorem choNilpotentSurjection_isUnit_iff {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hI : IsNilpotent (RingHom.ker f)) (a : R) :
    IsUnit (f a) ↔ IsUnit a := by
  constructor
  · intro h
    apply (IsNilpotent.isUnit_quotient_mk_iff hI).mp
    apply (isUnit_map_iff (f.quotientKerEquivOfSurjective hf) _).mp
    exact h
  · intro h
    exact h.map f

/-- Positive-level residue detects formal units through the whole regular determinant. -/
theorem residueUnit_isUnit_iff (r : ℕ) (hr : 0<r)
    (g : L.unitMonoid D (CongruenceRing D.uniformizer r)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    IsUnit (L.unitMonoidScalarMap D (D.densityResidueReduction r hr) g) ↔
      IsUnit g := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rw [L.unitMonoid_isUnit_iff_det D κ,
    L.unitMonoid_isUnit_iff_det D (CongruenceRing D.uniformizer r)]
  change IsUnit (L.unitizationDeterminant D κ
    (L.unitizationScalarMap D (D.densityResidueReduction r hr) g.val)) ↔ _
  rw [← L.unitizationDeterminant_natural D (D.densityResidueReduction r hr)]
  exact choNilpotentSurjection_isUnit_iff (D.densityResidueReduction r hr).toRingHom
    (D.density_residueReduction_surjective r hr)
    (D.density_residueReduction_kernel_nilpotent r hr) _

/-- A whole zero-residue additive tensor correction preserves two-sided units. -/
theorem residueUnit_add_isUnit (r : ℕ) (hr : 0<r)
    (g : L.stableTensorUnits D (CongruenceRing D.uniformizer r))
    (X : CongruenceRing D.uniformizer r ⊗[A] L.stableEnd D)
    (hX : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) X=0) :
    IsUnit (L.unitMonoidPoint D _ (g.val.val.snd+X)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply (L.residueUnit_isUnit_iff D r hr _).mp
  have he : L.unitMonoidScalarMap D (D.densityResidueReduction r hr)
      (L.unitMonoidPoint D _ (g.val.val.snd+X)) =
      L.unitMonoidScalarMap D (D.densityResidueReduction r hr) g.val := by
    apply Subtype.ext
    apply Unitization.toProd_injective
    apply Prod.ext
    · change (D.densityResidueReduction r hr) 1 =
        (D.densityResidueReduction r hr) g.val.val.fst
      rw [g.val.property]
    · change ScalarExtension.map (D.densityResidueReduction r hr) (g.val.val.snd+X)=
        ScalarExtension.map (D.densityResidueReduction r hr) g.val.val.snd
      rw [map_add,hX,add_zero]
  rw [he]
  exact g.isUnit.map (L.unitMonoidScalarMap D (D.densityResidueReduction r hr))
end LocalDensityMass.BasedLattice
