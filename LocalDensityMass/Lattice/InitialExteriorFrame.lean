import LocalDensityMass.Lattice.InitialExteriorBasis
import LocalDensityMass.Lattice.InitialNormExteriorValue

/-! Initial frame of the exterior lattice, with its determinant value. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

/-- J0-basis coordinates in the standard base-field exterior basis. -/
def initialExteriorFrame :
    Matrix (Set.powersetCard (Fin n) 2) (Set.powersetCard (Fin n) 2) F :=
  fun i j => ((Pi.basisFun F (Fin n)).exteriorPower 2).repr
    ((L.initialExteriorBasis D j).val) i

private theorem initialFrame_field_column (k : Fin n) :
    ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin'
      (Pi.basisFun F (Fin n) k) =
    fun j => algebraMap A F
      ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero k).val j) := by
  rw [Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one]
  funext j
  simp [initialNormInclusionMatrix,LinearMap.toMatrix_apply]

private theorem initialFrame_exterior_column (s : Set.powersetCard (Fin n) 2) :
    L.initialExteriorMap D
      ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero).exteriorPower 2 s) =
    exteriorPower.map 2 ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin'
      ((Pi.basisFun F (Fin n)).exteriorPower 2 s) := by
  let t := Set.powersetCard.ofFinEmbEquiv.symm s
  let b := L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero
  have he : b ∘ t = ![b (t 0),b (t 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply]
  change L.initialExteriorMap D (exteriorPower.ιMulti A 2 (b ∘ t)) =
    exteriorPower.map 2 ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin'
      (exteriorPower.ιMulti F 2 (Pi.basisFun F (Fin n) ∘ t))
  rw [he,L.initialExteriorMap_wedge D,exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti F 2)
  funext i
  fin_cases i
  · exact (L.initialFrame_field_column D (t 0)).symm
  · exact (L.initialFrame_field_column D (t 1)).symm

/-- The frame is exactly the exterior square of the B0 inclusion. -/
theorem initialExteriorFrame_eq :
    L.initialExteriorFrame D =
      LinearMap.toMatrix ((Pi.basisFun F (Fin n)).exteriorPower 2)
        ((Pi.basisFun F (Fin n)).exteriorPower 2)
        (exteriorPower.map 2 ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin') := by
  ext i j
  change ((Pi.basisFun F (Fin n)).exteriorPower 2).repr
    ((L.initialExteriorBasis D j).val) i = _
  rw [L.initialExteriorBasis_apply D,LinearMap.toMatrix_apply]
  exact congrArg (fun z => ((Pi.basisFun F (Fin n)).exteriorPower 2).repr z i)
    (L.initialFrame_exterior_column D j)

/-- Initial determinant value,after lambda finiteness and on the same F. -/
theorem initialExteriorFrame_signed_value :
    DVR.value D.uniformizer D.uniformizer_irreducible (L.initialExteriorFrame D).det =
      (n-1) • (((L.normCongruenceIndex D 0).toNat : ℤ) : WithTop ℤ) := by
  letI : AddCommGroup (⋀[F]^2 (Fin n → F)) :=
    (⋀[F]^2 (Fin n → F)).addCommGroup
  rw [L.initialExteriorFrame_eq D,LinearMap.det_toMatrix]
  exact L.initialNorm_exterior_signed_value D
end LocalDensityMass.BasedLattice
