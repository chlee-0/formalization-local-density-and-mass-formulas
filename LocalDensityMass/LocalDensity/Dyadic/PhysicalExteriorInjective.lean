import LocalDensityMass.LocalDensity.Dyadic.PhysicalExterior
import LocalDensityMass.Geometry.WallForm.WallForm
import TauCeti.LinearAlgebra.BilinearForm.ExteriorSquare

/-! Comparison with the base-field rho.
The TauCeti equivalence is used over F, with inverse2 only there. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Exterior-skew equivalence on F/h, with all inputs internal. -/
def exteriorSkewEquiv :
    (⋀[F]^2 (Fin n → F)) ≃ₗ[F] skewAdjointLieSubalgebra (L.wallPairing F) := by
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  letI : Invertible (2:F) := invertibleOfNonzero (two_ne_zero : (2:F) ≠ 0)
  exact (L.wallPairing F).exteriorSquareEquivSkewAdjoint
    ((L.wallPairing F).toDual L.generic_nondegenerate).bijective
    (L.wallPairing_symmetric (T := F))

/-- Entire matrix rho agrees with this exact skew-endomorphism equivalence. -/
theorem exteriorSkewEquiv_toLin :
    (skewAdjointLieSubalgebra (L.wallPairing F)).toSubmodule.subtype.comp
      L.exteriorSkewEquiv.toLinearMap =
    (Matrix.toLin' : Matrix (Fin n) (Fin n) F ≃ₗ[F] Module.End F (Fin n → F)).toLinearMap.comp
      L.exteriorLieMap := by
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  letI : Invertible (2:F) := invertibleOfNonzero (two_ne_zero : (2:F) ≠ 0)
  let B := L.wallPairing F
  have hB : Function.Bijective B := (B.toDual L.generic_nondegenerate).bijective
  let e := B.exteriorSquareEquivSkewAdjoint hB (L.wallPairing_symmetric (T := F))
  let s : skewAdjointLieSubalgebra B →ₗ[F] Module.End F (Fin n → F) :=
    (skewAdjointLieSubalgebra B).toSubmodule.subtype
  change s.comp e.toLinearMap = _
  have he : s.comp e.toLinearMap =
      (Matrix.toLin' : Matrix (Fin n) (Fin n) F ≃ₗ[F] Module.End F (Fin n → F)).toLinearMap.comp
        L.exteriorLieMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    apply LinearMap.ext
    intro x
    funext a
    have hz : z = ![z 0,z 1] := by
      ext j
      fin_cases j <;> rfl
    rw [hz]
    change ((e (exteriorPower.ιMulti F 2 ![z 0,z 1]) : Module.End F (Fin n → F)) x) a =
      ((L.exteriorLieMap (exteriorPower.ιMulti F 2 ![z 0,z 1])) *ᵥ x) a
    rw [LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint_apply_ιMulti_apply,
      L.exteriorLieMap_wedge,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
    simp only [B,wallPairing,Matrix.toBilin'_apply',Pi.sub_apply,Pi.smul_apply,op_smul_eq_smul]
  exact he

/-- Same base-field matrix rho is injective. -/
theorem exteriorLieMap_injective : Function.Injective L.exteriorLieMap := by
  let e := L.exteriorSkewEquiv
  have heval (z : ⋀[F]^2 (Fin n → F)) :
      (e z : Module.End F (Fin n → F)) = Matrix.toLin' (L.exteriorLieMap z) :=
    LinearMap.congr_fun L.exteriorSkewEquiv_toLin z
  intro x y h
  apply e.injective
  apply Subtype.ext
  exact (heval x).trans ((congrArg Matrix.toLin' h).trans (heval y).symm)

-- Exact same rho equivalence permits the integral JL restriction Iso next.
-- The cotangent comparison/both inclusions remain independent.
end LocalDensityMass.BasedLattice
