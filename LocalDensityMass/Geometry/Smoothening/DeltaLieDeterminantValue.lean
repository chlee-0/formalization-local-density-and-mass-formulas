import LocalDensityMass.Geometry.Smoothening.DeltaLieSmithLength
import LocalDensityMass.Geometry.Smoothening.DeltaLieExteriorField
import LocalDensityMass.Lattice.GramExteriorValue

noncomputable section
open scoped Matrix BigOperators
namespace LocalDensityMass.VolumeMatrices
private theorem originalAltVolumeBasis_field
    {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [CharZero F] [Algebra A F] {n : ℕ}
    (s : Set.powersetCard (Fin n) 2) :
    ((altVolumeBasis A n s).val).map (algebraMap A F)=
      (integralAltExteriorEquiv F n ((Pi.basisFun F (Fin n)).exteriorPower 2 s)).val := by
  classical
  let t := Set.powersetCard.ofFinEmbEquiv.symm s
  have hA : Pi.basisFun A (Fin n) ∘ t =
      ![Pi.basisFun A (Fin n) (t 0),Pi.basisFun A (Fin n) (t 1)] := by
    ext i
    fin_cases i <;> rfl
  have hF : Pi.basisFun F (Fin n) ∘ t =
      ![Pi.basisFun F (Fin n) (t 0),Pi.basisFun F (Fin n) (t 1)] := by
    ext i
    fin_cases i <;> rfl
  change ((integralAltExteriorEquiv A n
    ((Pi.basisFun A (Fin n)).exteriorPower 2 s)).val).map (algebraMap A F)=_
  rw [exteriorPower.basis_apply,exteriorPower.basis_apply]
  change ((integralAltExteriorEquiv A n
    (exteriorPower.ιMulti A 2 (Pi.basisFun A (Fin n) ∘ t))).val).map (algebraMap A F)=
      (integralAltExteriorEquiv F n
        (exteriorPower.ιMulti F 2 (Pi.basisFun F (Fin n) ∘ t))).val
  rw [hA,hF,integralAltExteriorEquiv_wedge,integralAltExteriorEquiv_wedge]
  ext i j
  by_cases hi0 : i=t 0 <;> by_cases hi1 : i=t 1 <;>
    by_cases hj0 : j=t 0 <;> by_cases hj1 : j=t 1 <;>
      simp [Matrix.map_apply,Matrix.vecMulVec_apply,Pi.basisFun_apply,Pi.single_apply,
        hi0,hi1,hj0,hj1]
end LocalDensityMass.VolumeMatrices

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- A-basis matrix of whole JL relative to standard exterior2L over F. -/
def jlFrame : Matrix (Set.powersetCard (Fin n) 2) (Set.powersetCard (Fin n) 2) F :=
  fun i j => ((Pi.basisFun F (Fin n)).exteriorPower 2).repr
    ((L.jlVolumeBasis D j).val) i

/-- Whole coordinate matrix has exactly the manuscript's Gram/JL factorization. -/
theorem deltaLieCoordinateMatrix_field :
    (L.deltaLieCoordinateMatrix D).map (algebraMap A F)=
      LinearMap.toMatrix ((Pi.basisFun F (Fin n)).exteriorPower 2)
        ((Pi.basisFun F (Fin n)).exteriorPower 2)
        (exteriorPower.map 2 (L.gram.map (algebraMap A F)).toLin') *
          L.jlFrame D := by
  classical
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let bA := VolumeMatrices.altVolumeBasis A n
  let bF := (Pi.basisFun F (Fin n)).exteriorPower 2
  let C := L.deltaLieCoordinateMatrix D
  let eF := VolumeMatrices.integralAltExteriorEquiv F n
  let extG := exteriorPower.map 2 (L.gram.map (algebraMap A F)).toLin'
  have hcol (j : Set.powersetCard (Fin n) 2) :
      extG (L.jlVolumeBasis D j).val=
        ∑ i,algebraMap A F (C i j) • bF i := by
    apply eF.injective
    apply Subtype.ext
    have h := bA.sum_repr (L.deltaLieMap D (L.jlVolumeBasis D j))
    have hm := congrArg (fun z : LinearMap.ker (VolumeMatrices.symMap A n) =>
      z.val.map (algebraMap A F)) h
    have hb (i) : ((bA i).val).map (algebraMap A F)=(eF (bF i)).val :=
      VolumeMatrices.originalAltVolumeBasis_field i
    have hsum : ∑ i,algebraMap A F (C i j) • (eF (bF i)).val=
        (L.deltaLieMatrix D (L.jlVolumeBasis D j)).map (algebraMap A F) := by
      ext k l
      have hc (i) : bA.repr (L.deltaLieMap D (L.jlVolumeBasis D j)) i=C i j := by
        change _=LinearMap.toMatrix (L.jlVolumeBasis D)
          (VolumeMatrices.altVolumeBasis A n) (L.deltaLieMap D) i j
        rw [LinearMap.toMatrix_apply]
      have hh := congrArg (fun z : Matrix (Fin n) (Fin n) F => z k l) hm
      have hprojection : (L.deltaLieMap D (L.jlVolumeBasis D j)).val=
          L.deltaLieMatrix D (L.jlVolumeBasis D j) := by
        simp only [deltaLieMap,LinearMap.codRestrict_apply]
      rw [hprojection] at hh
      have hbk (i) : (eF (bF i)).val k l=algebraMap A F ((bA i).val k l) :=
        congrArg (fun M : Matrix (Fin n) (Fin n) F => M k l) (hb i).symm
      simpa only [Matrix.map_apply,Submodule.coe_sum,Submodule.coe_smul,Matrix.sum_apply,Matrix.smul_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hc,hbk] using hh

    change (L.gramExteriorMatrix (L.jlVolumeBasis D j).val)=_
    rw [← L.deltaLieMatrix_exterior_field D,← hsum,map_sum]
    simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul]
  ext i j
  change algebraMap A F (C i j)=_
  calc
    algebraMap A F (C i j)=bF.repr (∑ k,algebraMap A F (C k j) • bF k) i := by
      rw [bF.repr_sum_self]
    _=bF.repr (extG (L.jlVolumeBasis D j).val) i :=
      congrArg (fun z => bF.repr z i) (hcol j).symm
    _=_ := by
      have h := congrFun (extG.toMatrix_mulVec_repr bF bF
        (L.jlVolumeBasis D j).val) i
      simpa only [Matrix.mulVec,dotProduct,Matrix.mul_apply,jlFrame] using h.symm

/-- The JL A-basis frame has nonzero determinant over same F. -/
theorem jlFrame_det_ne_zero : (L.jlFrame D).det≠0 := by
  have hc : algebraMap A F (L.deltaLieCoordinateMatrix D).det≠0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.deltaLieCoordinateMatrix_det_ne_zero D)
  have h := congrArg Matrix.det (L.deltaLieCoordinateMatrix_field D)
  rw [Matrix.det_mul] at h
  have hm := (algebraMap A F).map_det (L.deltaLieCoordinateMatrix D)
  simp only [RingHom.mapMatrix_apply] at hm
  rw [← hm] at h
  intro hj
  rw [hj,mul_zero] at h
  exact hc h

/-- Signed integral quotient length in the paper’s determinant normalization. -/
theorem deltaLieQuotient_length_value :
    WithTop.map (fun k : ℕ => (k : ℤ))
      (Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
        LinearMap.range (L.deltaLieMap D))) =
      DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det+
      (n-1) • DVR.value D.uniformizer D.uniformizer_irreducible
        (L.gram.map (algebraMap A F)).det := by
  rw [L.deltaLieCoordinateMatrix_length D,
    ← DVR.value_algebraMap (F:=F) D.uniformizer D.uniformizer_irreducible]
  have hd := ((algebraMap A F).map_det (L.deltaLieCoordinateMatrix D)).symm
  simp only [RingHom.mapMatrix_apply] at hd
  rw [← hd,L.deltaLieCoordinateMatrix_field D,Matrix.det_mul,
    DVR.value_mul,LinearMap.det_toMatrix,L.gram_exterior_det_value D,add_comm]
end LocalDensityMass.BasedLattice
