import LocalDensityMass.Foundations.GroupSchemes.UnitMonoid
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Group.Submonoid.Units

/-! Finite-free unitization chart and its regular determinant. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Chart on the unitization; its first basis vector is the formal identity. -/
def unitizationBasis :
    Module.Basis (Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) R
      (Unitization R (R ⊗[A] L.stableEnd D)) :=
  ((Module.Basis.singleton Unit R).prod (L.stableTensorBasis D R)).map
    (Unitization.linearEquiv R R (R ⊗[A] L.stableEnd D)).symm

/-- The first coordinate is the scalar projection. -/
theorem unitizationBasis_repr_fst
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    (L.unitizationBasis D R).repr g (Sum.inl ())=g.fst := by
  change (Module.Basis.singleton Unit R).repr g.fst ()=g.fst
  exact Module.Basis.singleton_repr Unit R g.fst ()

/-- All other coordinates are exactly Ttilde tensor coordinates. -/
theorem unitizationBasis_repr_snd
    (g : Unitization R (R ⊗[A] L.stableEnd D))
    (i : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    (L.unitizationBasis D R).repr g (Sum.inr i)=
      (L.stableTensorBasis D R).repr g.snd i := rfl

/-- Matrix of left multiplication on the entire unitization. -/
def unitizationRegularMatrix
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    Matrix (Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)))
      (Unit ⊕ Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) R :=
  LinearMap.toMatrix (L.unitizationBasis D R) (L.unitizationBasis D R)
    (Algebra.lmul R (Unitization R (R ⊗[A] L.stableEnd D)) g)

/-- Determinant of the regular matrix, without any inverted physical Gram factor. -/
def unitizationDeterminant
    (g : Unitization R (R ⊗[A] L.stableEnd D)) : R :=
  (L.unitizationRegularMatrix D R g).det

/-- This regular determinant detects two-sided units over every receiver. -/
theorem unitization_isUnit_iff_det
    (g : Unitization R (R ⊗[A] L.stableEnd D)) :
    IsUnit g ↔ IsUnit (L.unitizationDeterminant D R g) := by
  letI := Module.Free.of_basis (L.unitizationBasis D R)
  letI := Module.Finite.of_basis (L.unitizationBasis D R)
  rw [unitizationDeterminant,unitizationRegularMatrix,LinearMap.det_toMatrix]
  exact (Algebra.lmul_isUnit_iff (R:=R)
    (A:=Unitization R (R ⊗[A] L.stableEnd D))).symm.trans
      (LinearMap.isUnit_iff_isUnit_det
        (Algebra.lmul R (Unitization R (R ⊗[A] L.stableEnd D)) g))

/-- The first-coordinate-one slice reflects units through the inclusion. -/
theorem unitMonoid_isUnit_iff (g : L.unitMonoid D R) :
    IsUnit g ↔ IsUnit g.val := by
  exact (Unitization.fstHom R (R ⊗[A] L.stableEnd D)).toRingHom.toMonoidHom.isUnit_eqLocusM_mk_iff
    (1 : Unitization R (R ⊗[A] L.stableEnd D) →* R) g.property

/-- Mstar membership is the regular-determinant unit condition. -/
theorem unitMonoid_isUnit_iff_det (g : L.unitMonoid D R) :
    IsUnit g ↔ IsUnit (L.unitizationDeterminant D R g.val) :=
  (L.unitMonoid_isUnit_iff D R g).trans (L.unitization_isUnit_iff_det D R g.val)
end LocalDensityMass.BasedLattice
