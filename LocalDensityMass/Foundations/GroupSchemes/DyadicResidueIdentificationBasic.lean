import LocalDensityMass.Lattice.LocalLattice
import LocalDensityMass.Foundations.LocalFields.LocalEtaleResidue

/-! Complete scalar residue identification, independent of geometric-point lifting. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass
universe u
namespace DyadicBase
open IsLocalRing
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Reduction identifies the canonical residue field with κ. -/
def residueFieldAlgEquiv : letI : Algebra A κ := D.reduction.toAlgebra
    ResidueField A ≃ₐ[A] κ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have hk : RingHom.ker (Algebra.ofId A κ).toRingHom=maximalIdeal A :=
    D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
  have e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A κ) D.reduction_surjective
  change (A ⧸ RingHom.ker (Algebra.ofId A κ).toRingHom) ≃ₐ[A] κ at e
  rw [hk] at e
  exact e

theorem residueFieldAlgEquiv_residue (a : A) : D.residueFieldAlgEquiv (residue A a)=D.reduction a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact D.residueFieldAlgEquiv.commutes a

end DyadicBase

end LocalDensityMass
