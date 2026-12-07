import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UnitOpenNaturality

/-! Whole Htilde coordinates of the rho-minus-h morphism. -/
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
local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Direct naturality of the same linear psi on the entire Htilde tensor. -/
theorem stableTensorPsi_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D) :
    ScalarExtension.map f (L.stableTensorPsi D R X)=
      L.stableTensorPsi D S (ScalarExtension.map f X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add,hX,hY]
  | tmul r X =>
    simp only [L.stableTensorPsi_tmul D R,ScalarExtension.map_tmul,
      L.stableTensorPsi_tmul D S]

/-- Whole rho-minus-h naturality;no matrix inclusion is cancelled on a receiver. -/
theorem stableTensorRhoDifference_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D) :
    ScalarExtension.map f (L.stableTensorRhoDifference D R X)=
      L.stableTensorRhoDifference D S (ScalarExtension.map f X) := by
  have hphi := L.stableTensorPhi_natural D R f X
  have hpsi := L.stableTensorPsi_natural D R f X
  simpa only [stableTensorRhoDifference,map_add,ScalarExtension.map,
    LinearMap.rTensor_def] using
      congrArg₂ (fun (C E : S ⊗[A] L.stableForms D) => C+E) hphi hpsi

/-- Entire Htilde coordinates of the rho-minus-h value. -/
def unitRhoCoordinates (g : L.unitMonoid D R)
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) : R :=
  (L.stableFormsTensorBasis D R).repr
    (L.stableTensorRhoDifference D R g.val.snd) j

/-- Every whole Htilde coordinate commutes with the monoid scalar map. -/
theorem unitRhoCoordinates_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (g : L.unitMonoid D R)
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    f (L.unitRhoCoordinates D R g j)=
      L.unitRhoCoordinates D S (L.unitMonoidScalarMap D f g) j := by
  change f ((L.stableFormsTensorBasis D R).repr
    (L.stableTensorRhoDifference D R g.val.snd) j)=
      (L.stableFormsTensorBasis D S).repr
        (L.stableTensorRhoDifference D S (ScalarExtension.map f g.val.snd)) j
  have hrho : TensorProduct.map f.toLinearMap LinearMap.id
      (L.stableTensorRhoDifference D R g.val.snd)=
      L.stableTensorRhoDifference D S
        (TensorProduct.map f.toLinearMap LinearMap.id g.val.snd) := by
    simpa only [ScalarExtension.map,LinearMap.rTensor_def] using
      L.stableTensorRhoDifference_natural D R f g.val.snd
  simpa only [ScalarExtension.map,LinearMap.rTensor_def] using
    (L.stableFormsTensorBasis_natural D R f
      (L.stableTensorRhoDifference D R g.val.snd) j).trans
        (congrArg (fun C => (L.stableFormsTensorBasis D S).repr C j) hrho)

/-- Universal polynomial for each same whole Htilde coordinate,before localization. -/
def unitRhoPolynomial
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    MvPolynomial (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A :=
  L.unitRhoCoordinates D _
    (L.unitCoordinatesEquiv D _ MvPolynomial.X) j

/-- Evaluation is the rho value, not a radical or matrix replacement. -/
theorem unitRhoPolynomial_aeval
    (x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R)
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    MvPolynomial.aeval x (L.unitRhoPolynomial D j)=
      L.unitRhoCoordinates D R (L.unitCoordinatesEquiv D R x) j := by
  have h := L.unitRhoCoordinates_natural D
    (MvPolynomial (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A)
    (MvPolynomial.aeval x) (L.unitCoordinatesEquiv D _ MvPolynomial.X) j
  rw [L.unitMonoidScalarMap_coordinates D] at h
  simpa only [unitRhoPolynomial,MvPolynomial.aeval_X] using h

/-- Affine coordinate ring of the same whole Htilde target. -/
abbrev formsParameterRing (_L : BasedLattice A F n) :=
  MvPolynomial (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) A

/-- Rho-minus-h ring map,restricted to the unit-open domain. -/
def unitRhoCoordinateMap :
    L.formsParameterRing →ₐ[A] L.unitOpenRing D :=
  MvPolynomial.aeval (fun j => algebraMap _ (L.unitOpenRing D)
    (L.unitRhoPolynomial D j))

/-- Every target coordinate has its whole localized polynomial image. -/
theorem unitRhoCoordinateMap_x
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    L.unitRhoCoordinateMap D (MvPolynomial.X j)=
      algebraMap _ (L.unitOpenRing D) (L.unitRhoPolynomial D j) :=
  MvPolynomial.aeval_X _ _

/-- On every receiving point, the ring map is exactly whole rho-minus-h. -/
theorem unitRhoCoordinateMap_point (f : L.unitOpenRing D →ₐ[A] R)
    (j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    f (L.unitRhoCoordinateMap D (MvPolynomial.X j))=
      L.unitRhoCoordinates D R (L.unitOpenPointEquiv D R f).val j := by
  rw [L.unitRhoCoordinateMap_x D]
  change (f.comp (Algebra.algHom A
    (MvPolynomial (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A)
    (L.unitOpenRing D))) (L.unitRhoPolynomial D j)=_
  rw [PrincipalOpen.restriction_eq_aeval,L.unitRhoPolynomial_aeval D R,
    L.unitOpenPointEquiv_val D R]
end LocalDensityMass.BasedLattice
