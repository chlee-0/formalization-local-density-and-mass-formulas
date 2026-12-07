import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic
import LocalDensityMass.Lattice.UnramifiedLatticeBaseChange

/-! Quotient descent of the same norm tensor action. The
intrinsic kernel range, both inverses and every quotient coefficient are actual;
residue quadratic target/scheme comparisons are separate. -/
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

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Whole canonical tensor inclusion commutes with every scalar algebra map. -/
theorem scalarSubmoduleMap_natural {T : Type u} [CommRing T] [Algebra A T]
    (M : Submodule A (Fin n → A)) (φ : S →ₐ[A] T) (w : S ⊗[A] M) :
    L.scalarSubmoduleMap M (ScalarExtension.map φ w) =
      fun k => φ (L.scalarSubmoduleMap M w k) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
    ext k
    exact (map_zero φ).symm
  | add w z hw hz =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hw, hz]
    ext k
    exact (map_add φ _ _).symm
  | tmul a x =>
    rw [ScalarExtension.map_tmul, L.scalarSubmoduleMap_tmul, L.scalarSubmoduleMap_tmul]
    ext k
    rw [map_mul, φ.commutes]

/-- The tensor of the entire quotient map. -/
def tensorResidualProjection (i : ℕ) :
    S ⊗[A] L.normLattice D.uniformizer i →ₗ[S] S ⊗[A] L.Residual D i :=
  (L.quadraticKernel D i).mkQ.baseChange S

end LocalDensityMass.BasedLattice
