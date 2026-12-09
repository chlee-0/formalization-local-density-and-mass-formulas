import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroSchemeLift
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-! The augmentation cotangent space commutes with passage to the special fibre. -/

open scoped TensorProduct
open TauCeti.Bialgebra

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R] (J : Ideal A)

variable {C D : Type*} [CommRing C] [Algebra A C] [CommRing D] [Algebra A D]

/-- Scalar extension of a map of affine tests. -/
def fibreAlgMap (a : C →ₐ[A] D) : Fibre J C →ₐ[A ⧸ J] Fibre J D :=
  Algebra.TensorProduct.map (AlgHom.id (A ⧸ J) (A ⧸ J)) a

@[simp] theorem fibreAlgMap_reduce (a : C →ₐ[A] D) (c : C) :
    fibreAlgMap J a (reduceAlg J c) = reduceAlg J (a c) := rfl

@[simp] theorem counit_reduceAlg (r : R) :
    Coalgebra.counit (R := A ⧸ J) (reduceAlg J r) =
      algebraMap A (A ⧸ J) (Coalgebra.counit (R := A) r) := by
  exact DFunLike.congr_fun
    (Bialgebra.counitAlgHom_comp_includeRight (R := A) (A := A ⧸ J) (B := R)) r

private def specializeCotangent :
    CotangentSpace A R →ₗ[A] CotangentSpace (A ⧸ J) (Fibre J R) :=
  Ideal.Cotangent.lift
    (((cotangentMap (A ⧸ J) (Fibre J R)).restrictScalars A).comp
      ((reduceAlg J).toLinearMap.comp ((AugmentationIdeal A R).subtype.restrictScalars A)))
    (fun x y => by
      have hx : Coalgebra.counit (R := A) (x : R) = 0 := x.property
      have hy : Coalgebra.counit (R := A) (y : R) = 0 := y.property
      change cotangentMap (A ⧸ J) (Fibre J R) (reduceAlg J ((x : R) * (y : R))) = 0
      simp only [map_mul, cotangentMap_mul, counit_reduceAlg, hx, hy, map_zero,
        zero_smul, add_zero])

private theorem specializeCotangent_apply (r : R) :
    specializeCotangent J (cotangentMap A R r) =
      cotangentMap (A ⧸ J) (Fibre J R) (reduceAlg J r) := by
  rw [cotangentMap_apply, specializeCotangent, Ideal.Cotangent.lift_toCotangent]
  change cotangentMap (A ⧸ J) (Fibre J R)
    (reduceAlg J (r - algebraMap A R (Coalgebra.counit (R := A) r))) = _
  rw [map_sub, AlgHom.commutes, map_sub, IsScalarTower.algebraMap_apply A (A ⧸ J) (Fibre J R)]
  rw [← counit_reduceAlg (J := J) r]
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, cotangentMap_one, smul_zero, sub_zero]

private def extendDisplacement :
    Fibre J R →ₗ[A ⧸ J] ((A ⧸ J) ⊗[A] CotangentSpace A R) :=
  ((TensorProduct.mk A (A ⧸ J) (CotangentSpace A R) 1).comp
    (cotangentMap A R)).liftBaseChange (A ⧸ J)

private theorem extendDisplacement_reduceAlg (r : R) :
    extendDisplacement J (reduceAlg J r) = 1 ⊗ₜ[A] cotangentMap A R r := by
  exact LinearMap.liftBaseChange_one_tmul _ _ _

private theorem extendDisplacement_mul (x y : Fibre J R) :
    extendDisplacement J (x * y) =
      Coalgebra.counit (R := A ⧸ J) x • extendDisplacement J y +
      Coalgebra.counit (R := A ⧸ J) y • extendDisplacement J x := by
  obtain ⟨x, rfl⟩ := reduceAlg_surjective (C := R) J x
  obtain ⟨y, rfl⟩ := reduceAlg_surjective (C := R) J y
  rw [← map_mul, extendDisplacement_reduceAlg, cotangentMap_mul, TensorProduct.tmul_add]
  simp only [extendDisplacement_reduceAlg, counit_reduceAlg, algebraMap_smul,
    TensorProduct.tmul_smul]

private def liftCotangent :
    CotangentSpace (A ⧸ J) (Fibre J R) →ₗ[A ⧸ J] ((A ⧸ J) ⊗[A] CotangentSpace A R) :=
  Ideal.Cotangent.lift
    ((extendDisplacement J).comp
      ((AugmentationIdeal (A ⧸ J) (Fibre J R)).subtype.restrictScalars (A ⧸ J)))
    (fun x y => by
      have hx : Coalgebra.counit (R := A ⧸ J) (x : Fibre J R) = 0 := x.property
      have hy : Coalgebra.counit (R := A ⧸ J) (y : Fibre J R) = 0 := y.property
      change extendDisplacement J ((x : Fibre J R) * (y : Fibre J R)) = 0
      rw [extendDisplacement_mul, hx, hy, zero_smul, zero_smul, add_zero])

private theorem liftCotangent_apply (x : Fibre J R) :
    liftCotangent J (cotangentMap (A ⧸ J) (Fibre J R) x) = extendDisplacement J x := by
  rw [cotangentMap_apply, liftCotangent, Ideal.Cotangent.lift_toCotangent]
  change extendDisplacement J (x - algebraMap (A ⧸ J) (Fibre J R)
    (Coalgebra.counit (R := A ⧸ J) x)) = _
  have h : extendDisplacement J (1 : Fibre J R) = 0 := by
    calc
      extendDisplacement J (1 : Fibre J R) = extendDisplacement J (reduceAlg J (1 : R)) :=
        congrArg (extendDisplacement J) (map_one (reduceAlg (C := R) J)).symm
      _ = 0 := by rw [extendDisplacement_reduceAlg, cotangentMap_one, TensorProduct.tmul_zero]
  simp only [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero, sub_zero]

theorem cotangentDisplacement_surjective :
    Function.Surjective (cotangentMap A R) := fun p => by
  obtain ⟨x, rfl⟩ := (AugmentationIdeal A R).toCotangent_surjective p
  exact ⟨x, cotangentMap_augmentation A R x⟩

/-- Extension of scalars identifies the cotangent space with the cotangent space
of the special fibre. -/
def cotangentFibreEquiv :
    ((A ⧸ J) ⊗[A] CotangentSpace A R) ≃ₗ[A ⧸ J] CotangentSpace (A ⧸ J) (Fibre J R) :=
  LinearEquiv.ofLinearMap ((specializeCotangent J).liftBaseChange (A ⧸ J)) (liftCotangent J)
    (by
      apply LinearMap.ext
      intro p
      obtain ⟨r, rfl⟩ := cotangentDisplacement_surjective (A := A ⧸ J) (R := Fibre J R) p
      obtain ⟨r, rfl⟩ := reduceAlg_surjective (C := R) J r
      simp only [LinearMap.comp_apply, liftCotangent_apply, extendDisplacement_reduceAlg,
        LinearMap.liftBaseChange_one_tmul, specializeCotangent_apply, LinearMap.id_apply])
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a p
      obtain ⟨r, rfl⟩ := cotangentDisplacement_surjective (A := A) (R := R) p
      simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, specializeCotangent_apply,
        map_smul, liftCotangent_apply, extendDisplacement_reduceAlg, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, LinearMap.id_apply])

@[simp] theorem cotangentFibreEquiv_apply (r : R) :
    cotangentFibreEquiv J (1 ⊗ₜ[A] cotangentMap A R r) =
      cotangentMap (A ⧸ J) (Fibre J R) (reduceAlg J r) := by
  exact (LinearMap.liftBaseChange_one_tmul _ _ _).trans (specializeCotangent_apply J r)

end
end LocalDensityMass.Foundations.ConradB35
