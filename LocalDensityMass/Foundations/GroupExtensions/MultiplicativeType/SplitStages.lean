import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.LevelSteps
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitCorollary

/-! On `D(M)`, the scalar tensor of the group algebra is the group algebra
over the new scalars, with the same character labels. -/

noncomputable section

open WithConv CategoryTheory
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R S T M : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]

def splitScalarEquiv : ScalarHopfHom A R (MonoidAlgebra A M) S ≃ SplitHom A R M S where
  toFun f := (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)).toBialgHom.comp f
  invFun f := (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)).symm.toBialgHom.comp f
  left_inv f := BialgHom.ext fun r => by
    let e := MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)
    change e.symm (e (f r)) = f r
    exact e.symm_apply_apply (f r)
  right_inv f := BialgHom.ext fun r => by
    let e := MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)
    change e (e.symm (f r)) = f r
    exact e.apply_symm_apply (f r)

private theorem scalarTensor_natural (φ : S →ₐ[A] T) (x : S ⊗[A] MonoidAlgebra A M) :
    MonoidAlgebra.scalarTensorBialgEquiv A T (G := M)
      (Algebra.TensorProduct.map φ (AlgHom.id A (MonoidAlgebra A M)) x) =
    MonoidAlgebra.mapAlgHom M φ (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      MonoidAlgebra.scalarTensorBialgEquiv_tmul]
    ext m
    simp [MonoidAlgebra.coeff_mapAlgHom, Algebra.smul_def]

theorem splitScalarEquiv_changeScalarHom (φ : S →ₐ[A] T)
    (f : ScalarHopfHom A R (MonoidAlgebra A M) S) :
    splitScalarEquiv (changeScalarHom φ f) = changeSplit φ (splitScalarEquiv f) := by
  apply restrictSplit_injective
  rw [restrictSplit_changeSplit]
  apply AlgHom.ext
  intro r
  change MonoidAlgebra.scalarTensorBialgEquiv A T (G := M)
    (restrictScalarHom (changeScalarHom φ f) r) =
    MonoidAlgebra.mapAlgHom M φ (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)
      (restrictScalarHom f r))
  rw [restrictScalarHom_changeScalarHom, AlgHom.comp_apply]
  exact scalarTensor_natural φ _

theorem splitScalarEquiv_conjugateScalarHom (c : Point A R S)
    (f : ScalarHopfHom A R (MonoidAlgebra A M) S) :
    toConv (restrictSplit (splitScalarEquiv (conjugateScalarHom c f))) =
      conjugateCoordinates c (restrictSplit (splitScalarEquiv f)) := by
  let e := (MonoidAlgebra.scalarTensorBialgEquiv A S (G := M)).toAlgEquiv.toAlgHom
  change AlgHom.mapValue (e.restrictScalars A)
    (toConv (restrictScalarHom (conjugateScalarHom c f))) = _
  rw [restrictScalarHom_conjugateScalarHom]
  have he : (e.restrictScalars A).comp (IsScalarTower.toAlgHom A S _) =
      (IsScalarTower.toAlgHom A S (MonoidAlgebra S M)).comp (AlgHom.id A S) :=
    AlgHom.ext e.commutes
  rw [mapValue_conjugatePoint (AlgHom.id A S) _ he]
  simp only [AlgHom.mapValue_id, MonoidHom.id_apply] <;> rfl

variable [Group.FG M]

theorem groupAlgebra_multiplicativeType :
    IsMultiplicativeType (CommHopfAlgCat.of A (MonoidAlgebra A M)) :=
  isMultiplicativeType_of_isSplit _
    ⟨TauCeti.FGCommGrpCat.of M, ⟨Iso.refl _⟩⟩

variable [Algebra.Smooth A R] (J : Ideal A)

theorem liftStep
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := MonoidAlgebra A M) J)
    (n : ℕ) : Function.Surjective (stepHom (R := R) (M := M) J n) := by
  intro f₀
  obtain ⟨f, hf⟩ := scalarStep_surjective J comparison_of_upstream
    groupAlgebra_multiplicativeType n (splitScalarEquiv.symm f₀)
  refine ⟨splitScalarEquiv f, ?_⟩
  rw [stepHom, ← splitScalarEquiv_changeScalarHom]
  exact (congrArg splitScalarEquiv hf).trans (splitScalarEquiv.apply_symm_apply _)

theorem stepTransitivity
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := MonoidAlgebra A M) J) :
    StepTransitivity (R := R) (M := M) J := by
  intro n f g h
  let F := (splitScalarEquiv (A := A) (R := R) (M := M) (S := Level J (n + 1))).symm f
  let G := (splitScalarEquiv (A := A) (R := R) (M := M) (S := Level J (n + 1))).symm g
  have hstep : scalarStep J n F = scalarStep J n G := by
    apply splitScalarEquiv.injective
    simpa only [scalarStep, stepHom, splitScalarEquiv_changeScalarHom, F, G,
      Equiv.apply_symm_apply] using h
  obtain ⟨c, hc, hconj⟩ := scalarStep_transitive J comparison_of_upstream
    groupAlgebra_multiplicativeType n F G hstep
  refine ⟨c, hc, ?_⟩
  have hh := splitScalarEquiv_conjugateScalarHom c F
  rw [hconj] at hh
  simpa only [F, G, Equiv.apply_symm_apply] using hh.symm

end LocalDensityMass.Foundations.ConradB35
