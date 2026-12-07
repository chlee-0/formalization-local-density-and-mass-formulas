import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.StageMaps
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroSchemeLift

/-! The quotient of an adjacent thickening and scalar extension through it. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A S T R B : Type u} [CommRing A]
  [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
  [CommRing R] [HopfAlgebra A R] [CommRing B] [HopfAlgebra A B]

abbrev scalarKernel (φ : S →ₐ[A] T) : Ideal S := RingHom.ker φ.toRingHom

def quotientScalarEquiv (φ : S →ₐ[A] T) (hφ : Function.Surjective φ) :
    (S ⧸ scalarKernel φ) ≃ₐ[A] T :=
  Ideal.quotientKerAlgEquivOfSurjective hφ

theorem quotientScalarEquiv_comp (φ : S →ₐ[A] T) (hφ : Function.Surjective φ) :
    (quotientScalarEquiv φ hφ).toAlgHom.comp (Ideal.Quotient.mkₐ A (scalarKernel φ)) = φ :=
  AlgHom.ext (Ideal.quotientKerAlgEquivOfSurjective_mk hφ)

def fibreTowerEquiv (I : Ideal S) (C : Type u) [CommRing C] [HopfAlgebra A C] :
    Fibre I (S ⊗[A] C) ≃ₐc[S ⧸ I] (S ⧸ I) ⊗[A] C :=
  TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A S C (S ⧸ I)

def fibreTowerHom (I : Ideal S)
    (f : Fibre I (S ⊗[A] R) →ₐc[S ⧸ I] Fibre I (S ⊗[A] B)) :
    ScalarHopfHom A R B (S ⧸ I) :=
  (fibreTowerEquiv (A := A) I B).toBialgHom.comp (f.comp (fibreTowerEquiv (A := A) I R).symm.toBialgHom)

def fibreTowerHomEquiv (I : Ideal S) :
    (Fibre I (S ⊗[A] R) →ₐc[S ⧸ I] Fibre I (S ⊗[A] B)) ≃ ScalarHopfHom A R B (S ⧸ I) where
  toFun := fibreTowerHom I
  invFun f := (fibreTowerEquiv (A := A) I B).symm.toBialgHom.comp (f.comp (fibreTowerEquiv (A := A) I R).toBialgHom)
  left_inv f := BialgHom.ext fun x => by
    change (fibreTowerEquiv (A := A) I B).symm
      ((fibreTowerEquiv (A := A) I B)
        (f ((fibreTowerEquiv (A := A) I R).symm ((fibreTowerEquiv (A := A) I R) x)))) = f x
    rw [BialgEquiv.symm_apply_apply, BialgEquiv.symm_apply_apply]
  right_inv f := BialgHom.ext fun x => by
    change (fibreTowerEquiv (A := A) I B)
      ((fibreTowerEquiv (A := A) I B).symm
        (f ((fibreTowerEquiv (A := A) I R) ((fibreTowerEquiv (A := A) I R).symm x)))) = f x
    rw [BialgEquiv.apply_symm_apply, BialgEquiv.apply_symm_apply]

theorem fibreTowerHom_scalarHom (I : Ideal S) (f : ScalarHopfHom A R B S) :
    fibreTowerHom I (scalarHom f) = changeScalarHom (Ideal.Quotient.mkₐ A I) f := by
  apply restrictScalarHom_injective
  rw [restrictScalarHom_changeScalarHom]
  apply AlgHom.ext
  intro r
  change (fibreTowerEquiv (A := A) I B) ((scalarHom f)
    ((fibreTowerEquiv (A := A) I R).symm (1 ⊗ₜ[A] r))) = _
  simp only [fibreTowerEquiv, scalarHom,
    TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
    Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    TensorProduct.baseChangeTowerBialgEquiv_one_tmul, AlgHom.comp_apply, restrictScalarHom_apply]
  congr 1 <;> ext s <;> rfl

theorem changeScalarHom_id (f : ScalarHopfHom A R B S) :
    changeScalarHom (AlgHom.id A S) f = f := by
  apply restrictScalarHom_injective
  rw [restrictScalarHom_changeScalarHom]
  have h : Algebra.TensorProduct.map (AlgHom.id A S) (AlgHom.id A B) =
      AlgHom.id A (S ⊗[A] B) := by
    apply Algebra.TensorProduct.ext <;> ext <;> simp
  rw [h, AlgHom.id_comp]

theorem changeScalarHom_equiv_injective (e : S ≃ₐ[A] T) :
    Function.Injective (changeScalarHom (R := R) (B := B) e.toAlgHom) := by
  intro f g h
  have hh := congrArg (changeScalarHom e.symm.toAlgHom) h
  simpa only [changeScalarHom_comp, AlgEquiv.symm_comp, changeScalarHom_id] using hh

def prescribedFibreHom (φ : S →ₐ[A] T) (hφ : Function.Surjective φ)
    (f : ScalarHopfHom A R B T) :
    Fibre (scalarKernel φ) (S ⊗[A] R) →ₐc[S ⧸ (scalarKernel φ)] Fibre (scalarKernel φ) (S ⊗[A] B) :=
  (fibreTowerHomEquiv (scalarKernel φ)).symm
    (changeScalarHom (quotientScalarEquiv φ hφ).symm.toAlgHom f)

theorem prescribedFibreHom_eq_iff (φ : S →ₐ[A] T) (hφ : Function.Surjective φ)
    (f : ScalarHopfHom A R B S) (f₀ : ScalarHopfHom A R B T) :
    scalarHom f = prescribedFibreHom φ hφ f₀ ↔ changeScalarHom φ f = f₀ := by
  let I := scalarKernel φ
  let e := quotientScalarEquiv φ hφ
  let E := fibreTowerHomEquiv (A := A) (R := R) (B := B) I
  have h₁ : E (scalarHom f) = changeScalarHom (Ideal.Quotient.mkₐ A I) f :=
    fibreTowerHom_scalarHom I f
  have h₂ : E (prescribedFibreHom φ hφ f₀) = changeScalarHom e.symm.toAlgHom f₀ :=
    E.apply_symm_apply _
  rw [← E.injective.eq_iff, h₁, h₂, ← (changeScalarHom_equiv_injective e).eq_iff,
    changeScalarHom_comp, changeScalarHom_comp, quotientScalarEquiv_comp,
    AlgEquiv.comp_symm, changeScalarHom_id]

end LocalDensityMass.Foundations.ConradB35
