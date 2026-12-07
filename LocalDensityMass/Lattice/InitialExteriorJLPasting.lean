import LocalDensityMass.Lattice.InitialExteriorFrame
import LocalDensityMass.Geometry.Smoothening.DeltaLieDeterminantValue

/-! Initial/whole JL comparison in the internal bases. -/
noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

private theorem initialFiltration_le_whole :
    L.exteriorFiltration D 0 ≤ L.integralExteriorLattice D := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  exact le_iSup (L.latticeWedge D) j

/-- Inclusion of J0 into the same whole physical JL. -/
def initialToJL : L.exteriorFiltration D 0 →ₗ[A] L.integralExteriorLattice D :=
  Submodule.inclusion (L.initialFiltration_le_whole D)

private theorem initialToJL_injective : Function.Injective (L.initialToJL D) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : L.integralExteriorLattice D => z.val) h

private theorem initialToJL_range :
    LinearMap.range (L.initialToJL D) =
      (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hy
    exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩

/-- Integral coordinate matrix of the inclusion in internal bases. -/
def initialJLInclusionMatrix :
    Matrix (Set.powersetCard (Fin n) 2) (Set.powersetCard (Fin n) 2) A :=
  LinearMap.toMatrix (L.initialExteriorBasis D) (L.jlVolumeBasis D)
    (L.initialToJL D)

/-- Whole quotient length, with a nonzero inclusion determinant. -/
theorem initialJL_length_det :
    Module.length A ((L.integralExteriorLattice D) ⧸
      (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype) =
        IsDiscreteValuationRing.addVal A (L.initialJLInclusionMatrix D).det ∧
      (L.initialJLInclusionMatrix D).det ≠ 0 := by
  have h := VolumeMatrices.smith_length_det
    (L.initialExteriorBasis D) (L.jlVolumeBasis D)
    (L.initialToJL D) (L.initialToJL_injective D)
  rw [L.initialToJL_range D] at h
  exact h

/-- Entire coordinate-frame pasting, with same inclusion and A/F actions. -/
theorem initialJLFrames_paste :
    L.initialExteriorFrame D = L.jlFrame D *
      (L.initialJLInclusionMatrix D).map (algebraMap A F) := by
  classical
  let b0 := L.initialExteriorBasis D
  let bJ := L.jlVolumeBasis D
  let bF := (Pi.basisFun F (Fin n)).exteriorPower 2
  let C := L.initialJLInclusionMatrix D
  have hcol (j : Set.powersetCard (Fin n) 2) :
      (b0 j).val = ∑ k,algebraMap A F (C k j) • (bJ k).val := by
    have h := congrArg (fun z : L.integralExteriorLattice D => z.val)
      (bJ.sum_repr (L.initialToJL D (b0 j)))
    have hc (k) : bJ.repr (L.initialToJL D (b0 j)) k = C k j := by
      change _ = LinearMap.toMatrix b0 bJ (L.initialToJL D) k j
      rw [LinearMap.toMatrix_apply]
    simp only [Submodule.coe_sum,Submodule.coe_smul,hc] at h
    simpa only [IsScalarTower.algebraMap_smul,initialToJL,Submodule.inclusion_apply]
      using h.symm
  ext i j
  change bF.repr ((b0 j).val) i = _
  rw [hcol]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.map_apply,jlFrame]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

/-- Signed initial/whole-JL quotient value triangle, without caller certificates. -/
theorem initialJL_signed_value_relation :
    DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det +
      WithTop.map (fun k : ℕ => (k : ℤ))
        (Module.length A ((L.integralExteriorLattice D) ⧸
          (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)) =
      (n-1) • (((L.normCongruenceIndex D 0).toNat : ℤ) : WithTop ℤ) := by
  rw [(L.initialJL_length_det D).1,
    ← DVR.value_algebraMap (F:=F) D.uniformizer D.uniformizer_irreducible]
  have hd := ((algebraMap A F).map_det (L.initialJLInclusionMatrix D)).symm
  simp only [RingHom.mapMatrix_apply] at hd
  rw [← hd,← DVR.value_mul,← Matrix.det_mul,← L.initialJLFrames_paste D,
    L.initialExteriorFrame_signed_value D]
end LocalDensityMass.BasedLattice
