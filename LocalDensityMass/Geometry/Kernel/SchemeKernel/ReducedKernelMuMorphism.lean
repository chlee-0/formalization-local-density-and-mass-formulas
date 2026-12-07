import LocalDensityMass.Geometry.Kernel.SchemeKernel.ReducedKernelMuLabels

/-! Assemble a group-scheme homomorphism from an entire homomorphism of the
split cyclic labels. No exact-order integral point is an input. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace LocalDensityMass.Manuscript.Section05

universe u
attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction PolynomialCyclicSplit

variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (affine (A := A) R)] (O : Type u) [CommRing O] [Algebra A O]
  (l : ℕ) [NeZero l]
  (χ : Multiplicative (ZMod l) →* (affine (A := A) O ⟶ affine (A := A) R))

def reducedKernelfamilyCoefficients : R →ₐ[A] (IntegralCyclicScheme.labels.{u} l → O) where
  toFun r c := coordinates R (χ c.down) r
  map_zero' := funext fun c => map_zero (coordinates R (χ c.down))
  map_one' := funext fun c => map_one (coordinates R (χ c.down))
  map_add' r s := funext fun c => map_add (coordinates R (χ c.down)) r s
  map_mul' r s := funext fun c => map_mul (coordinates R (χ c.down)) r s
  commutes' a := funext fun c => (coordinates R (χ c.down)).commutes a

def reducedKernelconstantMorphism : IntegralCyclicScheme.constant O l ⟶
    IntegralCyclicScheme.target (A := A) R O :=
  (IntegralCyclicScheme.points (A := A) R O (IntegralCyclicScheme.labels.{u} l → O)).symm
    (affineMap (reducedKernelfamilyCoefficients R O l χ))

theorem reduced_kernelconstant_morphism_points :
    IntegralCyclicScheme.points (A := A) R O (IntegralCyclicScheme.labels.{u} l → O)
      (reducedKernelconstantMorphism R O l χ) = affineMap (reducedKernelfamilyCoefficients R O l χ) :=
  (IntegralCyclicScheme.points (A := A) R O (IntegralCyclicScheme.labels.{u} l → O)).apply_symm_apply _

theorem reduced_kernelconstant_morphism_evaluation (c : Multiplicative (ZMod l)) :
    IntegralCyclicScheme.points (A := A) R O O
      (IntegralCyclicScheme.evaluation O l c ≫ reducedKernelconstantMorphism R O l χ) = χ c := by
  rw [IntegralCyclicScheme.evaluation, IntegralCyclicScheme.points_natural,
    reduced_kernelconstant_morphism_points]
  apply (coordinatesEquiv R).injective
  change coordinates R _ = coordinates R _
  rw [coordinates_comp, coordinates_affineMap] <;> rfl

theorem reduced_kernelfamily_multiplication (p : IntegralCyclicScheme.labels.{u} l ×
    IntegralCyclicScheme.labels.{u} l) (w : R ⊗[A] R) :
    Algebra.TensorProduct.lift
      (((IntegralCyclicScheme.leftCoefficients O l).restrictScalars A).comp
        (reducedKernelfamilyCoefficients R O l χ))
      (((IntegralCyclicScheme.rightCoefficients O l).restrictScalars A).comp
        (reducedKernelfamilyCoefficients R O l χ)) (fun _ _ => Commute.all _ _) w p =
    Algebra.TensorProduct.lift (coordinates R (χ p.1.down)) (coordinates R (χ p.2.down))
      (fun _ _ => Commute.all _ _) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add w v hw hv => simp only [map_add, Pi.add_apply, hw, hv]
  | tmul r s => simp only [Algebra.TensorProduct.lift_tmul]; rfl

theorem reduced_kernelconstant_morphism_mul :
    letI := IntegralCyclicScheme.constantGroup O l
    letI := IntegralCyclicScheme.targetGroup (A := A) R O
    μ[IntegralCyclicScheme.constant O l] ≫ reducedKernelconstantMorphism R O l χ =
      (reducedKernelconstantMorphism R O l χ ⊗ₘ reducedKernelconstantMorphism R O l χ) ≫
        μ[IntegralCyclicScheme.target (A := A) R O] := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  let f := reducedKernelconstantMorphism R O l χ
  have h : affineMap (FiniteFunctionGroup.productCoefficients (k := O)
      (C := IntegralCyclicScheme.labels.{u} l)) ≫ f =
      (affineMap (IntegralCyclicScheme.leftCoefficients O l) ≫ f) *
        (affineMap (IntegralCyclicScheme.rightCoefficients O l) ≫ f) := by
    apply (IntegralCyclicScheme.points (A := A) R O
      (IntegralCyclicScheme.labels.{u} l × IntegralCyclicScheme.labels.{u} l → O)).injective
    rw [map_mul, IntegralCyclicScheme.points_natural, IntegralCyclicScheme.points_natural,
      IntegralCyclicScheme.points_natural]
    rw [reduced_kernelconstant_morphism_points]
    apply (coordinatesEquiv R).injective
    change coordinates R _ = coordinates R _
    rw [coordinates_mul, coordinates_comp, coordinates_comp, coordinates_comp]
    simp only [coordinates_affineMap]
    apply AlgHom.ext
    intro r
    funext p
    simp only [AlgHom.comp_apply]
    rw [reduced_kernelfamily_multiplication]
    change coordinates R (χ (p.1.down * p.2.down)) r = _
    rw [map_mul, coordinates_mul] <;> rfl
  have hh : IntegralCyclicScheme.pairComparison O l ≫ μ[IntegralCyclicScheme.constant O l] ≫ f =
      IntegralCyclicScheme.pairComparison O l ≫ (f ⊗ₘ f) ≫
        μ[IntegralCyclicScheme.target (A := A) R O] := by
    rw [← Category.assoc, IntegralCyclicScheme.pairComparison_mul, h]
    rw [Hom.mul_def, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
      rw [← Category.assoc, IntegralCyclicScheme.pairComparison_fst]
    · simp [Category.assoc]
      rw [← Category.assoc, IntegralCyclicScheme.pairComparison_snd]
  apply Over.OverMorphism.ext
  letI := IntegralCyclicScheme.pairComparison_epi O l
  apply (cancel_epi (IntegralCyclicScheme.pairComparison O l).left).mp
  exact congrArg (fun z => z.left) hh

variable [Nontrivial O] (a : O) (ha : a ^ l = 1)
  (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))

def reducedKernelmuMorphism : scheme (O := O) l ⟶ IntegralCyclicScheme.target (A := A) R O :=
  (schemeIso l a ha hu).inv ≫ reducedKernelconstantMorphism R O l χ

theorem reduced_kernelmu_morphism_isMonHom :
    letI := schemeGroup l a ha hu
    letI := IntegralCyclicScheme.targetGroup (A := A) R O
    IsMonHom (reducedKernelmuMorphism R O l χ a ha hu) := by
  letI := IntegralCyclicScheme.constantGroup O l
  letI := schemeGroup l a ha hu
  letI := IntegralCyclicScheme.targetGroup (A := A) R O
  letI := schemeIso_isMonHom l a ha hu
  letI : IsMonHom (reducedKernelconstantMorphism R O l χ) :=
    IntegralCyclicScheme.isMonHom_of_multiplication _ (reduced_kernelconstant_morphism_mul R O l χ)
  change IsMonHom ((schemeIso l a ha hu).inv ≫ reducedKernelconstantMorphism R O l χ)
  infer_instance

theorem reduced_kernelmu_morphism_evaluation (c : Multiplicative (ZMod l)) :
    reducedKernelmuEval l a ha hu R (reducedKernelmuMorphism R O l χ a ha hu) c = χ c := by
  simp only [reducedKernelmuEval, reducedKernelmuMorphism, IntegralMuScheme.labelledPoint,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact reduced_kernelconstant_morphism_evaluation R O l χ c

end LocalDensityMass.Manuscript.Section05
