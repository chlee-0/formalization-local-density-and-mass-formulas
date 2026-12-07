import LocalDensityMass.Geometry.Smoothening.GlobalRhoSmooth
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The whole rho fibre as a tensor base change at zero. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

-- Prevent localization's induced C->A scalar action from replacing the rho action.
local instance rhoSMul :
    SMul L.formsParameterRing (L.unitOpenRing D) :=
  (L.unitRhoAlgebra D).toSMul
local instance rhoModule :
    Module L.formsParameterRing (L.unitOpenRing D) :=
  @Algebra.toModule L.formsParameterRing (L.unitOpenRing D) _ _
    (L.unitRhoAlgebra D)

/-- The h point is zero after the same rho-minus-h translation. -/
def formsZeroAlgebra : Algebra L.formsParameterRing A :=
  (MvPolynomial.aeval (fun _ => (0 : A)) : L.formsParameterRing →ₐ[A] A).toAlgebra

/-- This tower uses only the zero-point A-scalar equation. -/
theorem formsZeroAlgebra_tower :
    letI := L.formsZeroAlgebra
    IsScalarTower A L.formsParameterRing A := by
  letI := L.formsZeroAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => (MvPolynomial.aeval_C _ a).symm

/-- Every target variable is retained. No radical is taken. -/
def formsZeroIdeal : Ideal L.formsParameterRing :=
  Ideal.span (Set.range MvPolynomial.X)

/-- The zero-point quotient, with its C-action. -/
def formsZeroQuotientEquiv :
    letI := L.formsZeroAlgebra
    (L.formsParameterRing ⧸ L.formsZeroIdeal) ≃ₐ[L.formsParameterRing] A := by
  let C := L.formsParameterRing
  let J := L.formsZeroIdeal
  letI := L.formsZeroAlgebra
  letI : IsScalarTower A C A := L.formsZeroAlgebra_tower
  let f : C →ₐ[C] A := Algebra.ofId C A
  have hJ : ∀ x, x ∈ J → f x=0 := by
    change J ≤ RingHom.ker f.toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact MvPolynomial.aeval_X (fun _ => (0 : A)) j
  let e : C ⧸ J →ₐ[C] A := Ideal.Quotient.liftₐ J f hJ
  let q : C →ₐ[A] C ⧸ J := Ideal.Quotient.mkₐ A J
  have hback : (Algebra.ofId A (C ⧸ J)).comp
      (MvPolynomial.aeval (fun _ => (0 : A)) : C →ₐ[A] A)=q := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))).symm
  let g : A →ₐ[C] C ⧸ J :=
    { (algebraMap A (C ⧸ J)) with
      commutes' := fun x => AlgHom.congr_fun hback x }
  exact AlgEquiv.ofAlgHom e g
    (by apply AlgHom.ext; intro a; exact MvPolynomial.aeval_C _ a)
    (by apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro x; exact AlgHom.congr_fun hback x)

/-- Extension of the whole zero ideal gives EXACTLY the rho ideal. -/
theorem wholeRhoIdeal_eq_map :
    letI := L.unitRhoAlgebra D
    L.wholeRhoIdeal D=(L.formsZeroIdeal).map
      (algebraMap L.formsParameterRing (L.unitOpenRing D)) := by
  letI := L.unitRhoAlgebra D
  rw [formsZeroIdeal,Ideal.map_span,wholeRhoIdeal]
  congr 1
  exact Set.range_comp (L.unitRhoCoordinateMap D) MvPolynomial.X

/-- Whole quotient equals B-left base change, preserving the A-action. -/
def wholeRhoFibreTensorEquiv :
    letI := L.unitRhoAlgebra D
    letI := L.formsZeroAlgebra
    L.wholeRhoFibreRing D ≃ₐ[A]
      (L.unitOpenRing D ⊗[L.formsParameterRing] A) := by
  let C := L.formsParameterRing
  let B := L.unitOpenRing D
  letI := L.unitRhoAlgebra D
  letI := L.formsZeroAlgebra
  letI : IsScalarTower A C B := L.unitRhoAlgebra_tower D
  letI : IsScalarTower A C A := L.formsZeroAlgebra_tower
  letI : IsScalarTower A B (B ⊗[C] A) := TensorProduct.isScalarTower_left
  let e : L.wholeRhoFibreRing D ≃ₐ[B] B ⊗[C] A :=
    (Ideal.quotientEquivAlgOfEq B (L.wholeRhoIdeal_eq_map D)).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B L.formsZeroIdeal).trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
          L.formsZeroQuotientEquiv))
  exact e.restrictScalars A

/-- The forward left leg is the entire quotient map. -/
theorem wholeRhoFibreTensorEquiv_mk (b : L.unitOpenRing D) :
    letI := L.unitRhoAlgebra D
    letI := L.formsZeroAlgebra
    L.wholeRhoFibreTensorEquiv D
      (Ideal.Quotient.mk (L.wholeRhoIdeal D) b)=b ⊗ₜ[L.formsParameterRing] (1 : A) := by
  letI := L.unitRhoAlgebra D
  letI := L.formsZeroAlgebra
  simp [wholeRhoFibreTensorEquiv]

/-- The inverse retains both scalar and quotient legs on every pure tensor. -/
theorem wholeRhoFibreTensorEquiv_symm_tmul (b : L.unitOpenRing D) (a : A) :
    letI := L.unitRhoAlgebra D
    letI := L.formsZeroAlgebra
    (L.wholeRhoFibreTensorEquiv D).symm
      (b ⊗ₜ[L.formsParameterRing] a)=
      Ideal.Quotient.mk (L.wholeRhoIdeal D) b *
        algebraMap A (L.wholeRhoFibreRing D) a := by
  letI := L.unitRhoAlgebra D
  letI := L.formsZeroAlgebra
  letI : IsScalarTower A L.formsParameterRing (L.unitOpenRing D) :=
    L.unitRhoAlgebra_tower D
  apply (L.wholeRhoFibreTensorEquiv D).injective
  rw [AlgEquiv.apply_symm_apply,map_mul,L.wholeRhoFibreTensorEquiv_mk D,
    AlgEquiv.commutes]
  change b ⊗ₜ[L.formsParameterRing] a=
    (b ⊗ₜ[L.formsParameterRing] (1 : A))*
      (algebraMap A (L.unitOpenRing D) a ⊗ₜ[L.formsParameterRing] (1 : A))
  letI : IsScalarTower A L.formsParameterRing A := L.formsZeroAlgebra_tower
  have hbal : (algebraMap A (L.unitOpenRing D) a ⊗ₜ[L.formsParameterRing] (1 : A))=
      ((1 : L.unitOpenRing D) ⊗ₜ[L.formsParameterRing] a) := by
    have ha : algebraMap L.formsParameterRing A
        (algebraMap A L.formsParameterRing a)=a :=
      (IsScalarTower.algebraMap_apply A L.formsParameterRing A a).symm
    exact (congrArg (fun z : L.unitOpenRing D =>
      z ⊗ₜ[L.formsParameterRing] (1 : A))
        (IsScalarTower.algebraMap_apply A L.formsParameterRing (L.unitOpenRing D) a)).trans
      ((Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap A L.formsParameterRing a)).trans
        (congrArg (fun z : A => (1 : L.unitOpenRing D) ⊗ₜ[L.formsParameterRing] z) ha))
  rw [hbal,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

/-- Smoothness of the whole fibre, by the same rho base change. -/
theorem wholeRhoFibre_smooth : Algebra.Smooth A (L.wholeRhoFibreRing D) := by
  let C := L.formsParameterRing
  let B := L.unitOpenRing D
  letI := L.unitRhoAlgebra D
  letI := L.formsZeroAlgebra
  letI : IsScalarTower A C B := L.unitRhoAlgebra_tower D
  letI : IsScalarTower A C A := L.formsZeroAlgebra_tower
  letI : Algebra.Smooth C B := L.unitRho_smooth D
  letI : IsScalarTower A C (B ⊗[C] A) := TensorProduct.isScalarTower
  letI : IsScalarTower A C (A ⊗[C] B) := TensorProduct.isScalarTower
  let e := (L.wholeRhoFibreTensorEquiv D).trans
    ((Algebra.TensorProduct.comm C B A).restrictScalars A)
  exact Algebra.Smooth.of_equiv e.symm
end LocalDensityMass.BasedLattice
