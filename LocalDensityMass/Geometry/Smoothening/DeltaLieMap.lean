import LocalDensityMass.Manuscript.Section06.ExteriorCotangentEquivalence
import LocalDensityMass.Foundations.LatticeTheory.IntegralSymmetrization
import LocalDensityMass.Lattice.GramSmith

/-! Integral deltaLie comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Source M=Mat_n(A), with same left multiplication by integral Gram. -/
def gramLeftMap : Matrix (Fin n) (Fin n) A →ₗ[A] Matrix (Fin n) (Fin n) A where
  toFun X := L.gram*X
  map_add' X Y := Matrix.mul_add _ _ _
  map_smul' a X := Matrix.mul_smul _ _ _

/-- Integral matrix of delta times the Lie vector of z. -/
def deltaLieMatrix : L.integralExteriorLattice D →ₗ[A]
    Matrix (Fin n) (Fin n) A where
  toFun z := L.gramLeftMap (L.identityDualMatrix D
    (L.geometricDilatationStage_identityDefect D 0)
    (L.integralExteriorCotangentEquiv D
      (L.geometricDilatationStage_identityDefect D 0) (le_refl _) z))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    simp only [map_smul]
    rfl

private theorem originalDeltaLieMatrix_mem (z : L.integralExteriorLattice D) :
    L.deltaLieMatrix D z ∈
      LinearMap.ker (VolumeMatrices.symMap A n) := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let ell := L.integralExteriorCotangentEquiv D m0 (le_refl _) z
  let N := L.identityDualMatrix D m0 ell
  have h := L.identityDualMatrix_gram D m0 ell
  change N.transpose*L.gram+L.gram*N=0 at h
  change VolumeMatrices.symMap A n (L.gram*N)=0
  apply Subtype.ext
  change L.gram*N+(L.gram*N).transpose=0
  rw [Matrix.transpose_mul,L.gram_symmetric]
  exact (add_comm _ _).trans h

/-- Same deltaLie lands in the whole sym kernel. -/
def deltaLieMap : L.integralExteriorLattice D →ₗ[A]
    LinearMap.ker (VolumeMatrices.symMap A n) :=
  (L.deltaLieMatrix D).codRestrict _ (L.originalDeltaLieMatrix_mem D)

/-- Every matrix coefficient retains same algebraMap,Gram and rho. -/
theorem deltaLieMatrix_field (z : L.integralExteriorLattice D) :
    (L.deltaLieMatrix D z).map (algebraMap A F) =
      L.gram.map (algebraMap A F)*L.exteriorLieMap z.val := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let ell := L.integralExteriorCotangentEquiv D m0 (le_refl _) z
  let N := L.identityDualMatrix D m0 ell
  have h := L.integralExteriorCotangentEquiv_matrix D m0 (le_refl _) z
  change N.map (algebraMap A F)=L.exteriorLieMap z.val at h
  change (L.gram*N).map (algebraMap A F)=_
  have hm := (algebraMap A F).mapMatrix.map_mul L.gram N
  simp only [RingHom.mapMatrix_apply] at hm
  rw [hm,h]

/-- Whole deltaLie image is the image of the source cotangent dual. -/
theorem deltaLieMatrix_range :
    LinearMap.range (L.deltaLieMatrix D) =
      (LinearMap.range (L.identityDualMatrix D
        (L.geometricDilatationStage_identityDefect D 0))).map L.gramLeftMap := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let e := L.integralExteriorCotangentEquiv D m0 (le_refl _)
  ext X
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨L.identityDualMatrix D m0 (e z),⟨e z,rfl⟩,rfl⟩
  · rintro ⟨Y,⟨ell,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective ell
    exact ⟨z,rfl⟩

private theorem originalDeltaLieMatrix_injective :
    Function.Injective (L.deltaLieMatrix D) := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let e := L.integralExteriorCotangentEquiv D m0 (le_refl _)
  intro z w h
  let X := L.identityDualMatrix D m0 (e z)
  let Y := L.identityDualMatrix D m0 (e w)
  change L.gram*X=L.gram*Y at h
  have hXY : X=Y := by
    ext i j
    have hc : L.gram.mulVecLin (fun k => X k j)=L.gram.mulVecLin (fun k => Y k j) := by
      ext k
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply]
        using congrArg (fun M : Matrix (Fin n) (Fin n) A => M k j) h
    exact congrFun (L.gramIntegral_injective hc) i
  have he : e z=e w := L.identityDualMatrix_injective D m0 hXY
  exact e.injective he

/-- Cotangent injection and generic Gram give injection internally. -/
theorem deltaLieMap_injective :
    Function.Injective (L.deltaLieMap D) := by
  intro z w h
  apply L.originalDeltaLieMatrix_injective D
  exact congrArg Subtype.val h
end LocalDensityMass.BasedLattice
