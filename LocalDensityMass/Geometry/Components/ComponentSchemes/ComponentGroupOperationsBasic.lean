import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup

/-! Counit, coinverse and comultiplication of same residue group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Counit of the residue group. -/
def residueGroupCounit (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] κ := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  exact AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m)

/-- Coinverse of the residue group. -/
def residueGroupCoinverse (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] L.componentResidueRing D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  exact AffineEtaleReduction.coinverse (A := κ) (L.componentResidueRing D m)

/-- Full comultiplication of the residue group. -/
def residueGroupComultiplication (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
    L.componentResidueRing D m →ₐ[κ]
      L.componentResidueRing D m ⊗[κ] L.componentResidueRing D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  exact AffineEtaleReduction.comultiplication (A := κ) (L.componentResidueRing D m)

end LocalDensityMass.BasedLattice
