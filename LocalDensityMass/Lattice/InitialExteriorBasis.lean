import LocalDensityMass.Lattice.InitialExteriorImage
import LocalDensityMass.Foundations.LatticeTheory.InitialNormFrame
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Initial exterior basis. Its determinant frame and physical JL
comparison remain separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

private theorem initialNormFieldMatrix_det_ne_zero :
    ((L.initialNormInclusionMatrix D).map (algebraMap A F)).det ≠ 0 := by
  have hd : ((L.initialNormInclusionMatrix D).map (algebraMap A F)).det =
      algebraMap A F (L.initialNormInclusionMatrix D).det := by
    simpa only [RingHom.mapMatrix_apply] using
      ((algebraMap A F).map_det (L.initialNormInclusionMatrix D)).symm
  rw [hd]
  simpa only [map_zero] using
    (IsFractionRing.injective A F).ne (L.initialNormInclusionMatrix_det_ne_zero D)

private theorem initialNormFieldMatrix_injective :
    Function.Injective ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin' :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (L.initialNormFieldMatrix_det_ne_zero D)))

private def initialNormFieldBasis : Module.Basis (Fin n) F (Fin n → F) :=
  (Pi.basisFun F (Fin n)).map
    (LinearEquiv.ofInjectiveEndo
      ((L.initialNormInclusionMatrix D).map (algebraMap A F)).toLin'
      (L.initialNormFieldMatrix_injective D))

private theorem initialNormFieldBasis_apply (j : Fin n) :
    L.initialNormFieldBasis D j =
      fun k => algebraMap A F
        ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero j).val k) := by
  rw [initialNormFieldBasis,Module.Basis.map_apply,LinearEquiv.coe_ofInjectiveEndo,
    Pi.basisFun_apply,Matrix.toLin'_apply]
  rw [Matrix.mulVec_single_one]
  funext k
  simp [initialNormInclusionMatrix,LinearMap.toMatrix_apply]

private theorem initialExteriorMap_basis_apply (s : Set.powersetCard (Fin n) 2) :
    L.initialExteriorMap D
      ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero).exteriorPower 2 s) =
    (L.initialNormFieldBasis D).exteriorPower 2 s := by
  rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family,
    initialExteriorMap,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.basis_apply,exteriorPower.ιMulti_family]
  change exteriorPower.ιMulti F 2 (fun k => fun j => algebraMap A F
      ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero
        (Set.powersetCard.ofFinEmbEquiv.symm s k)).val j)) = _
  apply congrArg (exteriorPower.ιMulti F 2)
  funext k
  exact (L.initialNormFieldBasis_apply D _).symm

/-- Injectivity of the same initial A-exterior map. -/
theorem initialExteriorMap_injective :
    Function.Injective (L.initialExteriorMap D) := by
  classical
  let b := (L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero).exteriorPower 2
  let v := (L.initialNormFieldBasis D).exteriorPower 2
  have hi : Function.Injective (fun a : A => a • (1 : F)) := by
    simpa only [Algebra.smul_def,mul_one] using IsFractionRing.injective A F
  have hv : LinearIndependent A v := v.linearIndependent.restrict_scalars hi
  have he : L.initialExteriorMap D = b.constr A v := by
    apply b.ext
    intro s
    rw [Module.Basis.constr_basis]
    exact L.initialExteriorMap_basis_apply D s
  rw [he]
  exact b.injective_constr_of_linearIndependent hv

/-- A-basis of the entire J_le0, with no caller certificate. -/
def initialExteriorBasis : Module.Basis (Set.powersetCard (Fin n) 2) A
    (L.exteriorFiltration D 0) :=
  ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero).exteriorPower 2).map
    ((LinearEquiv.ofInjective (L.initialExteriorMap D)
      (L.initialExteriorMap_injective D)).trans
      (LinearEquiv.ofEq _ _ (L.initialExteriorMap_range D)))
/-- Every basis vector is the initial exterior image, with both legs. -/
theorem initialExteriorBasis_apply (s : Set.powersetCard (Fin n) 2) :
    (L.initialExteriorBasis D s : ⋀[F]^2 (Fin n → F)) =
      L.initialExteriorMap D
        ((L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero).exteriorPower 2 s) := by
  simpa only [initialExteriorBasis,Module.Basis.map_apply,LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply,LinearEquiv.ofInjective_apply]
end LocalDensityMass.BasedLattice
