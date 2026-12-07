import LocalDensityMass.Foundations.GroupSchemes.UnitDerivative
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Unit-point correction over square-zero quotients. -/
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

/-- Nilpotent reduction detects units by the same regular determinant. -/
theorem unitMonoid_isUnit_quotient_iff (I : Ideal R) (hI : I^2=⊥)
    (g : L.unitMonoid D R) :
    IsUnit (L.unitMonoidScalarMap D (Ideal.Quotient.mkₐ A I) g) ↔ IsUnit g := by
  rw [L.unitMonoid_isUnit_iff_det D (R ⧸ I),
    L.unitMonoid_isUnit_iff_det D R]
  change IsUnit (L.unitizationDeterminant D (R ⧸ I)
    (L.unitizationScalarMap D (Ideal.Quotient.mkₐ A I) g.val)) ↔ _
  rw [←L.unitizationDeterminant_natural D (Ideal.Quotient.mkₐ A I)]
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using
    (IsNilpotent.isUnit_quotient_mk_iff (I:=I) (show IsNilpotent I from ⟨2,hI⟩)
      (x:=L.unitizationDeterminant D R g.val))

/-- The corrected monoid point reduces to the same initial formal unit. -/
theorem unitMonoid_correct_reduction (I : Ideal R)
    (g : L.stableTensorUnits D R) (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    L.unitMonoidScalarMap D (Ideal.Quotient.mkₐ A I)
      (L.unitMonoidPoint D R
        (g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C))=
      L.unitMonoidScalarMap D (Ideal.Quotient.mkₐ A I) g.val := by
  have hZ := L.stableTensorRhoDerivativeSection_quotient_zero D R I g C hC
  apply Subtype.ext
  apply Unitization.toProd_injective
  apply Prod.ext
  · change (Ideal.Quotient.mkₐ A I) 1=(Ideal.Quotient.mkₐ A I) g.val.val.fst
    rw [g.val.property]
  · change ScalarExtension.map (Ideal.Quotient.mkₐ A I)
      (g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C)=
        ScalarExtension.map (Ideal.Quotient.mkₐ A I) g.val.val.snd
    rw [map_sub,hZ,sub_zero]

/-- The correction is an unit, without a receiving matrix injection. -/
theorem unitMonoid_correct_isUnit (I : Ideal R) (hI : I^2=⊥)
    (g : L.stableTensorUnits D R) (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    IsUnit (L.unitMonoidPoint D R
      (g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C)) := by
  apply (L.unitMonoid_isUnit_quotient_iff D R I hI _).mp
  rw [L.unitMonoid_correct_reduction D R I g C hC]
  exact g.isUnit.map (L.unitMonoidScalarMap D (Ideal.Quotient.mkₐ A I))

/-- Formal-unit lift with prescribed whole-Htilde square-zero correction. -/
theorem stableTensorUnit_correct_exists (I : Ideal R) (hI : I^2=⊥)
    (g : L.stableTensorUnits D R) (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    ∃ g' : L.stableTensorUnits D R,
      L.stableTensorUnitScalarMap D (Ideal.Quotient.mkₐ A I) g'=
        L.stableTensorUnitScalarMap D (Ideal.Quotient.mkₐ A I) g ∧
      L.stableTensorRhoDifference D R g'.val.val.snd=
        L.stableTensorRhoDifference D R g.val.val.snd-C := by
  let m := L.unitMonoidPoint D R
    (g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C)
  have hm : IsUnit m := L.unitMonoid_correct_isUnit D R I hI g C hC
  obtain ⟨g',hg'⟩ := hm
  refine ⟨g',?_,?_⟩
  · apply Units.ext
    change L.unitMonoidScalarMap D (Ideal.Quotient.mkₐ A I) g'.val=_
    rw [hg']
    exact L.unitMonoid_correct_reduction D R I g C hC
  · have hv := congrArg (fun z : L.unitMonoid D R => z.val.snd) hg'
    change g'.val.val.snd=g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C at hv
    rw [hv]
    exact L.stableTensorRhoDifference_correct_squareZero D R I hI g C hC

/-- The unit-open point lifts with every prescribed whole-rho coordinate. -/
theorem unitOpenPoint_correct_exists (I : Ideal R) (hI : I^2=⊥)
    (f : L.unitOpenRing D →ₐ[A] R)
    (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    ∃ f' : L.unitOpenRing D →ₐ[A] R,
      (Ideal.Quotient.mkₐ A I).comp f'=(Ideal.Quotient.mkₐ A I).comp f ∧
      ∀ j, f' (L.unitRhoCoordinateMap D (MvPolynomial.X j))=
        f (L.unitRhoCoordinateMap D (MvPolynomial.X j))-
          (L.stableFormsTensorBasis D R).repr C j := by
  let e := L.unitOpenPointEquiv D R
  obtain ⟨g',hred,hrho⟩ := L.stableTensorUnit_correct_exists D R I hI (e f) C hC
  refine ⟨e.symm g',?_,?_⟩
  · apply (L.unitOpenPointEquiv D (R ⧸ I)).injective
    rw [L.unitOpenPointEquiv_natural D,L.unitOpenPointEquiv_natural D]
    change L.stableTensorUnitScalarMap D (Ideal.Quotient.mkₐ A I)
      (e (e.symm g'))=L.stableTensorUnitScalarMap D (Ideal.Quotient.mkₐ A I) (e f)
    rw [e.apply_symm_apply]
    exact hred
  · intro j
    rw [L.unitRhoCoordinateMap_point D R,L.unitRhoCoordinateMap_point D R]
    change (L.stableFormsTensorBasis D R).repr
      (L.stableTensorRhoDifference D R (e (e.symm g')).val.val.snd) j=
      (L.stableFormsTensorBasis D R).repr
        (L.stableTensorRhoDifference D R (e f).val.val.snd) j-
          (L.stableFormsTensorBasis D R).repr C j
    rw [e.apply_symm_apply,hrho,map_sub,Finsupp.sub_apply]
end LocalDensityMass.BasedLattice
