import LocalDensityMass.Geometry.Residual.TensorResidualProjectionBasic
import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic

/-! Whole tensor quotient presentation, projection and surjection. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [CommRing S] [Algebra A S]

/-- Exact receiving-linear presentation of the same tensor quotient. -/
def tensorResidualPresentation (i : ℕ) :
    S ⊗[A] L.Residual D i ≃ₗ[S]
      (S ⊗[A] L.normLattice D.uniformizer i) ⧸
        LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S) :=
  ScalarResidualQuotient.quotientEquiv (L.quadraticKernel D i)
    (LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S))
    (LinearEquiv.refl S _) (by simp)

theorem tensorResidualPresentation_projection (i : ℕ)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorResidualPresentation D i (L.tensorResidualProjection D i w) =
      Submodule.Quotient.mk w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.Quotient.mk_zero]
  | add w z hw hz => simp only [map_add, hw, hz, Submodule.Quotient.mk_add]
  | tmul a x => rfl

/-- Every whole residual tensor has a preimage in norm tensor module. -/
theorem tensorResidualProjection_surjective (i : ℕ) :
    Function.Surjective (L.tensorResidualProjection D (S := S) i) := by
  intro z
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective
    (LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S))
    (L.tensorResidualPresentation D i z)
  exact ⟨w, (L.tensorResidualPresentation D i).injective
    ((L.tensorResidualPresentation_projection D i w).trans hw)⟩

/-- The entire quotient projection commutes with every scalar map,
including nonflat and nonreduced receiving algebras. -/
theorem tensorResidualProjection_natural {T : Type u} [CommRing T] [Algebra A T]
    (i : ℕ) (φ : S →ₐ[A] T) (w : S ⊗[A] L.normLattice D.uniformizer i) :
    ScalarExtension.map φ (L.tensorResidualProjection D i w) =
      L.tensorResidualProjection D i (ScalarExtension.map φ w) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add w z hw hz =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hw, hz]
  | tmul a x => rfl

end LocalDensityMass.BasedLattice
