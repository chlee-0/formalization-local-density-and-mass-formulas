import LocalDensityMass.Geometry.Kernel.SchemeKernel.SplitMuPrimeLift

/-! The whole split polynomial μ_l morphism is determined by its labelled
sections. This compares the base-changed scheme, not just one matrix. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction PolynomialCyclicSplit

variable {O : Type u} [CommRing O] (l : ℕ) [NeZero l]

theorem reduced_kernelconstant_evaluation_mul (c d : Multiplicative (ZMod l)) :
    letI := IntegralCyclicScheme.constantGroup O l
    IntegralCyclicScheme.evaluation O l (c*d) =
      IntegralCyclicScheme.evaluation O l c * IntegralCyclicScheme.evaluation O l d := by
  letI := IntegralCyclicScheme.constantGroup O l
  apply (coordinatesEquiv (IntegralCyclicScheme.labels.{u} l → O)).injective
  change coordinates (IntegralCyclicScheme.labels.{u} l → O) _ =
    coordinates (IntegralCyclicScheme.labels.{u} l → O) _
  rw [coordinates_mul]
  have hcom : AffineEtaleReduction.comultiplication (A := O)
      (IntegralCyclicScheme.labels.{u} l → O) =
      FiniteFunctionGroup.comultiplication (k := O) (C := IntegralCyclicScheme.labels.{u} l) :=
    FiniteFunctionGroup.extracted_comultiplication_eq (k := O)
      (C := IntegralCyclicScheme.labels.{u} l)
  rw [hcom]
  simp only [IntegralCyclicScheme.evaluation, coordinates_affineMap]
  apply AlgHom.ext
  intro w
  change w ⟨c*d⟩ = Algebra.TensorProduct.lift
      (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨c⟩)
      (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨d⟩)
      (fun _ _ => Commute.all _ _)
      (FiniteFunctionGroup.comultiplication (k := O) (C := IntegralCyclicScheme.labels.{u} l) w)
  have h (t : (IntegralCyclicScheme.labels.{u} l → O) ⊗[O]
      (IntegralCyclicScheme.labels.{u} l → O)) :
      FiniteFunctionGroup.pairEquiv (k := O) (C := IntegralCyclicScheme.labels.{u} l) t (⟨c⟩,⟨d⟩) =
        Algebra.TensorProduct.lift
          (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨c⟩)
          (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨d⟩)
          (fun _ _ => Commute.all _ _) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add t s ht hs => simp only [map_add, Pi.add_apply, ht, hs]
    | tmul t s => rw [FiniteFunctionGroup.mixedEquiv_tmul, Algebra.TensorProduct.lift_tmul] <;> rfl
  exact (FiniteFunctionGroup.comultiplication_coefficient (k := O)
    (C := IntegralCyclicScheme.labels.{u} l) w ⟨c⟩ ⟨d⟩).symm.trans (h _)

variable [Nontrivial O] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))

def reducedKernelmuLabelHom :
    letI := schemeGroup l a ha hu
    Multiplicative (ZMod l) →* (affine (A := O) O ⟶ scheme (O := O) l) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  letI := schemeIso_isMonHom l a ha hu
  have hmul (c d : Multiplicative (ZMod l)) :
      IntegralMuScheme.labelledPoint O l a ha hu (c*d) =
        IntegralMuScheme.labelledPoint O l a ha hu c *
          IntegralMuScheme.labelledPoint O l a ha hu d := by
    simp only [IntegralMuScheme.labelledPoint, reduced_kernelconstant_evaluation_mul, MonObj.mul_comp]
  refine { toFun := IntegralMuScheme.labelledPoint O l a ha hu
           map_mul' := hmul
           map_one' := ?_ }
  have h := hmul 1 1
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

variable {A : Type u} [CommRing A] [Algebra A O]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]

def reducedKernelmuEval
    (f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O)
    (c : Multiplicative (ZMod l)) : affine (A := A) O ⟶ affine (A := A) R :=
  IntegralCyclicScheme.points (A := A) R O O
    (IntegralMuScheme.labelledPoint O l a ha hu c ≫ f)

def reducedKernelmuEvalHom
    (f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O)
    (hf : letI := schemeGroup l a ha hu
          letI := IntegralCyclicScheme.targetGroup (A := A) R O
          IsMonHom f) :
    Multiplicative (ZMod l) →* (affine (A := A) O ⟶ affine (A := A) R) := by
  letI := schemeGroup l a ha hu
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  letI := hf
  let post : (affine (A := O) O ⟶ scheme (O := O) l) →*
      (affine (A := O) O ⟶ IntegralCyclicScheme.target (A := A) R O) :=
    { toFun := fun p => p ≫ f
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }
  exact ((IntegralCyclicScheme.points (A := A) R O O).toMonoidHom.comp post).comp
    (reducedKernelmuLabelHom l a ha hu)

theorem reduced_kernelmu_eval_coordinates
    (f : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O)
    (c : Multiplicative (ZMod l)) (r : R) :
    coordinates R (reducedKernelmuEval l a ha hu R f c) r =
      labelledSplitting l a ha hu (splitMuCoordinates R l f r) ⟨c⟩ := by
  let S := coordinate (O := O) l
  letI : Algebra A S := ((algebraMap O S).comp (algebraMap A O)).toAlgebra
  letI : SMul A S := Algebra.toSMul
  letI : SMul O S := Algebra.toSMul
  letI : Module A S := Algebra.toModule
  letI : Module O S := Algebra.toModule
  letI : IsScalarTower A O S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := (Pi.evalAlgHom O (fun _ : IntegralCyclicScheme.labels.{u} l => O) ⟨c⟩).comp
    (labelledSplitting l a ha hu).toAlgHom
  have he : IntegralMuScheme.labelledPoint O l a ha hu c = affineMap e := by
    apply (coordinatesEquiv S).injective
    change coordinates S _ = coordinates S _
    rw [IntegralMuScheme.labelledPoint_coordinates, coordinates_affineMap] <;> rfl
  change coordinates R (IntegralCyclicScheme.points (A := A) R O O
    (IntegralMuScheme.labelledPoint O l a ha hu c ≫ f)) r = _
  rw [he, IntegralCyclicScheme.points_natural, coordinates_comp] <;> rfl

end LocalDensityMass.Manuscript.Section05
