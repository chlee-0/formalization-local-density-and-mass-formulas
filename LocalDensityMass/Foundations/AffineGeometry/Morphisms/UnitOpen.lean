import LocalDensityMass.Foundations.FlatDescent.UnitScalarNaturality
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen

/-! The formal unit group as a principal open in Ttilde coordinates. -/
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

/-- Entire affine coordinates identify the first-coordinate-one monoid. -/
def unitCoordinatesEquiv :
    (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R) ≃ L.unitMonoid D R :=
  (L.stableTensorBasis D R).equivFun.toEquiv.symm.trans
    (L.unitMonoidPointEquiv D R)

/-- The same unitization scalar map preserves all coordinates. -/
theorem unitCoordinates_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R) :
    L.unitizationScalarMap D f (L.unitCoordinatesEquiv D R x).val=
      (L.unitCoordinatesEquiv D S (fun i => f (x i))).val := by
  apply Unitization.toProd_injective
  apply Prod.ext
  · change f 1=1
    exact map_one f
  · change ScalarExtension.map f ((L.stableTensorBasis D R).equivFun.symm x)=
      (L.stableTensorBasis D S).equivFun.symm (fun i => f (x i))
    apply (L.stableTensorBasis D S).equivFun.injective
    funext i
    have h := L.stableTensorBasis_natural D R f
      ((L.stableTensorBasis D R).equivFun.symm x) i
    simpa only [ScalarExtension.map,LinearMap.rTensor_def,
      ←Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply] using h.symm

/-- Universal polynomial of the regular determinant of 1+X. -/
def unitDeterminantPolynomial :
    MvPolynomial (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A :=
  L.unitizationDeterminant D _
    (L.unitCoordinatesEquiv D _ MvPolynomial.X).val

/-- Evaluation recovers the entire regular determinant over every receiving A-algebra. -/
theorem unitDeterminantPolynomial_aeval
    (x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R) :
    MvPolynomial.aeval x (L.unitDeterminantPolynomial D)=
      L.unitizationDeterminant D R (L.unitCoordinatesEquiv D R x).val := by
  change (MvPolynomial.aeval x)
    (L.unitizationDeterminant D _
      (L.unitCoordinatesEquiv D _ MvPolynomial.X).val)=_
  rw [L.unitizationDeterminant_natural D,L.unitCoordinates_natural D]
  simp only [MvPolynomial.aeval_X]

/-- Two-sided units of the monoid are exactly the polynomial unit locus. -/
theorem unitCoordinates_isUnit_iff
    (x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R) :
    IsUnit (L.unitCoordinatesEquiv D R x) ↔
      IsUnit (MvPolynomial.aeval x (L.unitDeterminantPolynomial D)) := by
  rw [L.unitMonoid_isUnit_iff_det D R,
    L.unitDeterminantPolynomial_aeval D R]

/-- Principal-open coordinate ring. No physical Gram factor is inverted. -/
abbrev unitOpenRing := Localization.Away (L.unitDeterminantPolynomial D)

/-- The unit-open algebra is smooth and finitely presented over the DVR. -/
theorem unitOpen_smooth : Algebra.Smooth A (L.unitOpenRing D) :=
  PrincipalOpen.smooth (L.unitDeterminantPolynomial D)

/-- All receiving points of this principal open are exactly the formal units. -/
def unitOpenPointEquiv :
    (L.unitOpenRing D →ₐ[A] R) ≃ L.stableTensorUnits D R := by
  let e : {x : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) → R //
      IsUnit (MvPolynomial.aeval x (L.unitDeterminantPolynomial D))} ≃
      {g : L.unitMonoid D R // IsUnit g} :=
    Equiv.subtypeEquiv (L.unitCoordinatesEquiv D R)
      (fun x => (L.unitCoordinates_isUnit_iff D R x).symm)
  exact (PrincipalOpen.pointEquiv (L.unitDeterminantPolynomial D)).trans
    (e.trans (Submonoid.unitsTypeEquivIsUnitSubmonoid
      (M:=L.unitMonoid D R)).toEquiv.symm)

/-- Forward point coordinates are the same whole monoid element. -/
theorem unitOpenPointEquiv_val (f : L.unitOpenRing D →ₐ[A] R) :
    (L.unitOpenPointEquiv D R f).val=
      L.unitCoordinatesEquiv D R
        (PrincipalOpen.coordinates (L.unitDeterminantPolynomial D) f) := by
  exact IsUnit.unit_spec _

/-- The matrix of a represented point is exactly 1 plus its tensor image. -/
theorem unitOpenPointEquiv_matrix (f : L.unitOpenRing D →ₐ[A] R) :
    L.unitMonoidMatrix D R (L.unitOpenPointEquiv D R f).val=
      1+L.stableTensorMatrix D R
        (ScalarExtension.coordinateVector
          (L.smoothStageBasis (L.stabilizationIndex D))
          (PrincipalOpen.coordinates (L.unitDeterminantPolynomial D) f)) := by
  rw [L.unitMonoidMatrix_coordinates D R,L.unitOpenPointEquiv_val D R]
  rfl

/-- First inverse-array equation for every represented point. -/
theorem unitOpenPointEquiv_inverse_left (f : L.unitOpenRing D →ₐ[A] R) :
    (1+L.stableTensorMatrix D R (L.unitOpenPointEquiv D R f).val.val.snd)*
      (1+L.stableTensorMatrix D R ((L.unitOpenPointEquiv D R f)⁻¹).val.val.snd)=1 :=
  L.stableTensorUnits_matrix_inverse_left D R (L.unitOpenPointEquiv D R f)

/-- Second inverse-array equation,using the same inverse. -/
theorem unitOpenPointEquiv_inverse_right (f : L.unitOpenRing D →ₐ[A] R) :
    (1+L.stableTensorMatrix D R ((L.unitOpenPointEquiv D R f)⁻¹).val.val.snd)*
      (1+L.stableTensorMatrix D R (L.unitOpenPointEquiv D R f).val.val.snd)=1 :=
  L.stableTensorUnits_matrix_inverse_right D R (L.unitOpenPointEquiv D R f)
end LocalDensityMass.BasedLattice
