import LocalDensityMass.Lattice.UnramifiedLatticeBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen

/-! Complete basis matrix and exact unsaturated tensor-image formulation. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F : Type u} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The columns of an integral submodule basis in the lattice. -/
def submoduleBasisMatrix (_L : BasedLattice A F n) (M : Submodule A (Fin n → A)) (b : Basis (Fin n) A M) :
    Matrix (Fin n) (Fin n) A := fun k j => (b j).val k

variable {T : Type u} [CommRing T] [Algebra A T]

/-- All receiving matrix coefficients equal the literal tensor inclusion. -/
theorem submoduleBasisMatrix_mulVec (M : Submodule A (Fin n → A))
    (b : Basis (Fin n) A M) (x : Fin n → T) :
    (L.submoduleBasisMatrix M b).map (algebraMap A T) *ᵥ x =
      L.scalarSubmoduleMap (O := T) M (ScalarExtension.coordinateVector b x) := by
  rw [ScalarExtension.coordinateVector_eq_sum]
  simp only [map_sum, map_smul, L.scalarSubmoduleMap_tmul]
  ext k
  simp only [submoduleBasisMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_comm]

/-- The basis matrix has exactly the unsaturated tensor image. -/
theorem submoduleBasisMatrix_range (M : Submodule A (Fin n → A))
    (b : Basis (Fin n) A M) :
    LinearMap.range ((L.submoduleBasisMatrix M b).map (algebraMap A T)).mulVecLin =
      LinearMap.range (L.scalarSubmoduleMap (O := T) M) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨ScalarExtension.coordinateVector b x, (L.submoduleBasisMatrix_mulVec M b x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(b.baseChange T).equivFun x, ?_⟩
    rw [show ((L.submoduleBasisMatrix M b).map (algebraMap A T)).mulVecLin
      ((b.baseChange T).equivFun x) =
        (L.submoduleBasisMatrix M b).map (algebraMap A T) *ᵥ ((b.baseChange T).equivFun x) from rfl]
    rw [L.submoduleBasisMatrix_mulVec, ScalarExtension.coordinateVector_coordinates]

/-- Flat extension to the fraction field proves the determinant is
nonzero. This does not assert a unit determinant or saturation of the lattice. -/
theorem submoduleBasisMatrix_det_ne_zero (M : Submodule A (Fin n → A))
    (b : Basis (Fin n) A M) : (L.submoduleBasisMatrix M b).det ≠ 0 := by
  letI : Module.Flat A F := IsLocalization.flat F (nonZeroDivisors A)
  let W := L.submoduleBasisMatrix M b
  have hi : Function.Injective (W.map (algebraMap A F)).mulVec := by
    intro x y h
    apply (b.baseChange F).equivFun.symm.injective
    apply L.scalarSubmoduleMap_injective M
    exact ((L.submoduleBasisMatrix_mulVec M b x).symm.trans h).trans
      (L.submoduleBasisMatrix_mulVec M b y)
  have hu : IsUnit (W.map (algebraMap A F)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  intro hz
  apply hu.ne_zero
  calc
    (W.map (algebraMap A F)).det = algebraMap A F W.det := ((algebraMap A F).map_det W).symm
    _ = 0 := by rw [hz, map_zero]

end LocalDensityMass.BasedLattice
