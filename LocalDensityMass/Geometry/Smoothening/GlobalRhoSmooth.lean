import LocalDensityMass.Foundations.GroupSchemes.UnitSquareZeroLift

/-! Global smoothness of the same integral rho via square-zero lifting.
This is a formal-smoothness globalization comparison, distinct from Cho's GY00 invocation.
The paper’s relative-dimension conclusion is a separate obligation. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- The algebra structure is EXACTLY the checked whole rho coordinate morphism. -/
def unitRhoAlgebra : Algebra L.formsParameterRing (L.unitOpenRing D) :=
  (L.unitRhoCoordinateMap D).toAlgebra

/-- A-scalars agree on the rho algebra tower. -/
theorem unitRhoAlgebra_tower :
    letI := L.unitRhoAlgebra D
    IsScalarTower A L.formsParameterRing (L.unitOpenRing D) := by
  letI := L.unitRhoAlgebra D
  exact IsScalarTower.of_algebraMap_eq fun a => ((L.unitRhoCoordinateMap D).commutes a).symm

/-- Smoothness of the whole rho, with no caller lift or section certificate. -/
theorem unitRho_smooth :
    letI := L.unitRhoAlgebra D
    Algebra.Smooth L.formsParameterRing (L.unitOpenRing D) := by
  let C := L.formsParameterRing
  let B := L.unitOpenRing D
  letI := L.unitRhoAlgebra D
  letI : IsScalarTower A C B := L.unitRhoAlgebra_tower D
  letI : Algebra.Smooth A B := L.unitOpen_smooth D
  have hformal : Algebra.FormallySmooth C B := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro R _ _ I hI f0
    letI : Algebra A R := ((algebraMap C R).comp (algebraMap A C)).toAlgebra
    letI : IsScalarTower A C R := IsScalarTower.of_algebraMap_eq fun a => rfl
    letI : IsScalarTower A C (R ⧸ I) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change Ideal.Quotient.mk I (algebraMap C R (algebraMap A C a))=
          Ideal.Quotient.mk I (algebraMap C R (algebraMap A C a))
        rfl
    let q : R →ₐ[A] R ⧸ I := Ideal.Quotient.mkₐ A I
    obtain ⟨f,hf⟩ := Algebra.FormallySmooth.comp_surjective A B I hI (f0.restrictScalars A)
    let b := L.stableFormsTensorBasis D R
    let t : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n)) → R :=
      fun j => algebraMap C R (MvPolynomial.X j)
    let T := b.equivFun.symm t
    let E := L.stableTensorRhoDifference D R
      (L.unitOpenPointEquiv D R f).val.val.snd-T
    have hT (j) : b.repr T j=t j :=
      congrFun (b.equivFun.apply_symm_apply t) j
    have hE : ScalarExtension.map q E=0 := by
      apply (L.stableFormsTensorBasis D (R ⧸ I)).repr.injective
      ext j
      have hnat := L.stableFormsTensorBasis_natural D R q E j
      have hpoint := L.unitRhoCoordinateMap_point D R f j
      have hbase := AlgHom.congr_fun hf (L.unitRhoCoordinateMap D (MvPolynomial.X j))
      have htarget : q (t j)=f0 (algebraMap C B (MvPolynomial.X j)) :=
        ((Ideal.Quotient.mkₐ C I).commutes (MvPolynomial.X j)).trans
          (f0.commutes (MvPolynomial.X j)).symm
      have hzero : q (b.repr E j)=0 := by
        change q (b.repr
          (L.stableTensorRhoDifference D R
            (L.unitOpenPointEquiv D R f).val.val.snd-T) j)=0
        rw [map_sub,Finsupp.sub_apply,hT,map_sub]
        rw [show b.repr (L.stableTensorRhoDifference D R
          (L.unitOpenPointEquiv D R f).val.val.snd) j=
          f (L.unitRhoCoordinateMap D (MvPolynomial.X j)) from hpoint.symm]
        exact sub_eq_zero.mpr (hbase.trans htarget.symm)
      simpa only [ScalarExtension.map,LinearMap.rTensor_def,map_zero,Finsupp.zero_apply] using
        hnat.symm.trans hzero
    obtain ⟨f',hred,hcoords⟩ := L.unitOpenPoint_correct_exists D R I hI f E hE
    have hC : f'.comp (L.unitRhoCoordinateMap D)=IsScalarTower.toAlgHom A C R := by
      apply MvPolynomial.algHom_ext
      intro j
      have hz := hcoords j
      change f' (L.unitRhoCoordinateMap D (MvPolynomial.X j))=t j
      rw [hz]
      change f (L.unitRhoCoordinateMap D (MvPolynomial.X j))-
        b.repr (L.stableTensorRhoDifference D R
          (L.unitOpenPointEquiv D R f).val.val.snd-T) j=t j
      rw [map_sub,Finsupp.sub_apply,hT]
      have hp : b.repr (L.stableTensorRhoDifference D R
          (L.unitOpenPointEquiv D R f).val.val.snd) j=
          f (L.unitRhoCoordinateMap D (MvPolynomial.X j)) :=
        (L.unitRhoCoordinateMap_point D R f j).symm
      rw [hp]
      abel
    let fC : B →ₐ[C] R :=
      { f'.toRingHom with commutes' := fun x => AlgHom.congr_fun hC x }
    refine ⟨fC,?_⟩
    apply AlgHom.ext
    intro x
    change (Ideal.Quotient.mkₐ A I) (f' x)=f0 x
    exact (AlgHom.congr_fun hred x).trans (AlgHom.congr_fun hf x)
  letI : Algebra.FormallySmooth C B := hformal
  letI : Algebra.FinitePresentation C B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A C B
  exact ⟨inferInstance,inferInstance⟩
end LocalDensityMass.BasedLattice
