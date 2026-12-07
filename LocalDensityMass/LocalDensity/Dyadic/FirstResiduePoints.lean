import LocalDensityMass.Lattice.LocalLattice
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.WholeRhoFibre

/-! The first congruence quotient and its Cho residue points. -/

noncomputable section
namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
namespace DyadicBase
variable (D : DyadicBase A κ)

/-- First congruence quotient with the same residue A-action. -/
def densityFirstResidueAlgEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    CongruenceRing D.uniformizer 1 ≃ₐ[A] κ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let e : CongruenceRing D.uniformizer 1 ≃+* κ :=
    (Ideal.quotEquivOfEq (show Ideal.span {D.uniformizer ^ 1}=RingHom.ker D.reduction by
      rw [pow_one,D.reduction_kernel])).trans
        (D.reduction.quotientKerEquivOfSurjective D.reduction_surjective)
  exact {e with commutes' := fun _ => rfl}

@[simp]
theorem densityFirstResidueAlgEquiv_mk (a : A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    D.densityFirstResidueAlgEquiv (Ideal.Quotient.mk _ a)=D.reduction a := rfl
end DyadicBase

namespace BasedLattice
variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Both point maps come from the residue algebra equivalence. -/
def densityFirstResiduePointEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) ≃
      (L.wholeRhoFibreRing D →ₐ[A] κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact AlgEquiv.arrowCongr (AlgEquiv.refl) D.densityFirstResidueAlgEquiv

theorem card_FirstResiduePoints :
    letI : Algebra A κ := D.reduction.toAlgebra
    Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) =
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Nat.card_congr (L.densityFirstResiduePointEquiv D)

end BasedLattice
end LocalDensityMass
