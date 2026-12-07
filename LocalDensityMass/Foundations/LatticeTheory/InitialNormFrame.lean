import LocalDensityMass.Geometry.Smoothening.DeltaLieSmithLength
import LocalDensityMass.Invariants.NormCongruenceIndex
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen
import LocalDensityMass.Foundations.LocalFields.SignedValuation

noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Coordinates of the B_0 inclusion in the lattice. -/
def initialNormInclusionMatrix : Matrix (Fin n) (Fin n) A :=
  LinearMap.toMatrix
    (L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero)
    (Pi.basisFun A (Fin n)) (L.normLattice D.uniformizer 0).subtype

private theorem initialNorm_ambient_length :
    L.normCongruenceIndex D 0 =
      Module.length A ((Fin n → A) ⧸ L.normLattice D.uniformizer 0) := by
  have hA0 (x : Fin n → A) : x ∈ L.pairingLattice D.uniformizer 0 := by
    intro y
    simp
  let f : L.pairingLattice D.uniformizer 0 →ₗ[A]
      (Fin n → A) ⧸ L.normLattice D.uniformizer 0 :=
    (L.normLattice D.uniformizer 0).mkQ.comp
      (L.pairingLattice D.uniformizer 0).subtype
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := (L.normLattice D.uniformizer 0).mkQ_surjective z
    exact ⟨⟨x,hA0 x⟩,rfl⟩
  have hk : LinearMap.ker f = L.normLatticeIn D 0 := by
    ext x
    exact Submodule.Quotient.mk_eq_zero (L.normLattice D.uniformizer 0)
  have h := (f.quotKerEquivOfSurjective hf).length_eq
  rw [hk] at h
  exact h

/-- The initial norm-frame determinant value, without a caller basis or index certificate. -/
theorem initialNormInclusionMatrix_addVal :
    IsDiscreteValuationRing.addVal A (L.initialNormInclusionMatrix D).det =
      L.normCongruenceIndex D 0 := by
  have h := VolumeMatrices.smith_length_det
    (L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero)
    (Pi.basisFun A (Fin n)) (L.normLattice D.uniformizer 0).subtype
    (L.normLattice D.uniformizer 0).injective_subtype
  rw [Submodule.range_subtype] at h
  exact h.1.symm.trans (L.initialNorm_ambient_length D).symm

/-- Nonzero determinant for the same initial norm inclusion. -/
theorem initialNormInclusionMatrix_det_ne_zero :
    (L.initialNormInclusionMatrix D).det ≠ 0 := by
  exact (VolumeMatrices.smith_length_det
    (L.reflectionBasis D.uniformizer 0 D.uniformizer_irreducible.ne_zero)
    (Pi.basisFun A (Fin n)) (L.normLattice D.uniformizer 0).subtype
    (L.normLattice D.uniformizer 0).injective_subtype).2

/-- Signed value on the same fraction field,after lambda finiteness. -/
theorem initialNormInclusionMatrix_signed_value :
    DVR.value D.uniformizer D.uniformizer_irreducible
      ((L.initialNormInclusionMatrix D).map (algebraMap A F)).det =
        (((L.normCongruenceIndex D 0).toNat : ℤ) : WithTop ℤ) := by
  have hd : ((L.initialNormInclusionMatrix D).map (algebraMap A F)).det =
      algebraMap A F (L.initialNormInclusionMatrix D).det := by
    simpa only [RingHom.mapMatrix_apply] using
      ((algebraMap A F).map_det (L.initialNormInclusionMatrix D)).symm
  rw [hd,DVR.value_algebraMap,L.initialNormInclusionMatrix_addVal D,
    ← ENat.coe_toNat (L.normCongruenceIndex_ne_top D 0)]
  rfl
end LocalDensityMass.BasedLattice
