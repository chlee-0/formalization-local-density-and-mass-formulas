import LocalDensityMass.Geometry.Smoothening.DeltaLieMap
import LocalDensityMass.Lattice.AltExterior
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Same exterior2Gram and integral deltaLie field triangle. No length or volume claim. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Whole exterior2Gram followed by the skew matrix,over same F. -/
def gramExteriorMatrix : (⋀[F]^2 (Fin n → F)) →ₗ[F] Matrix (Fin n) (Fin n) F := by
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  exact (LinearMap.ker (VolumeMatrices.symMap F n)).subtype.comp
    ((VolumeMatrices.integralAltExteriorEquiv F n).toLinearMap.comp
      (exteriorPower.map 2 (L.gram.map (algebraMap A F)).toLin'))

/-- The entire exterior2Gram map equals left Gram multiplication of same rho. -/
theorem gramExteriorMatrix_eq_rho :
    L.gramExteriorMatrix =
      (mulLeftLinearMap (Fin n) F (L.gram.map (algebraMap A F))).comp L.exteriorLieMap := by
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let G := L.gram.map (algebraMap A F)
  have hG : G.transpose=G := L.gram_symmetric.map (algebraMap A F)
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro z
  have hz : z=![z 0,z 1] := by ext i;fin_cases i <;> rfl
  rw [hz]
  change (VolumeMatrices.integralAltExteriorEquiv F n
      (exteriorPower.map 2 G.toLin' (exteriorPower.ιMulti F 2 ![z 0,z 1]))).val =
    G*L.exteriorLieMap (exteriorPower.ιMulti F 2 ![z 0,z 1])
  rw [exteriorPower.map_apply_ιMulti]
  have hv : G.toLin' ∘ ![z 0,z 1]=![G*ᵥ z 0,G*ᵥ z 1] := by ext i;fin_cases i <;> rfl
  rw [hv,VolumeMatrices.integralAltExteriorEquiv_wedge,L.exteriorLieMap_wedge]
  change _=G*((Matrix.vecMulVec (z 0) (z 1)-Matrix.vecMulVec (z 1) (z 0))*G)
  rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMulVec_mul]
  have hv0 : z 0 ᵥ* G=G*ᵥ z 0 := by simpa only [hG] using Matrix.vecMul_transpose G (z 0)
  have hv1 : z 1 ᵥ* G=G*ᵥ z 1 := by simpa only [hG] using Matrix.vecMul_transpose G (z 1)
  rw [hv0,hv1]

variable {κ : Type u} [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Every integral deltaLie vector retains the full exterior2Gram field leg. -/
theorem deltaLieMatrix_exterior_field (z : L.integralExteriorLattice D) :
    (L.deltaLieMatrix D z).map (algebraMap A F)=
      L.gramExteriorMatrix z.val := by
  rw [L.deltaLieMatrix_field D z,L.gramExteriorMatrix_eq_rho]
  rfl
end LocalDensityMass.BasedLattice
