import LocalDensityMass.Manuscript.Section04.ReflectionGeneration
import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore

/-! Constant function algebra for the same terminal component
quotient, constructed from Cho fixedness and whole scalar coefficients. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance constantAlgebraGeometricGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance constantAlgebraComponentGroup : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m

/-- Old-class scalar permutations are trivial, with their inverse convention. -/
theorem scalarClass_fixed
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m) :
    L.scalarComponentEquiv D m σ c = c := by
  obtain ⟨d, rfl⟩ := (L.componentClassesEquiv D m).surjective c
  rw [← L.scalarComponentGroupEquiv_classes]
  have h := L.galoisComponent_fixed D m hm σ.symm d
  change L.scalarComponentGroupEquiv D m σ.symm.symm d = d at h
  simpa only [AlgEquiv.symm_symm] using congrArg (L.componentClassesEquiv D m) h

/-- Every invariant function coefficient lies in the residue field. -/
theorem constantComponent_coefficient
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    ∃ a : κ, algebraMap κ (AlgebraicClosure κ) a = f.val c := by
  apply SemilinearFunctions.fixed_scalar_range
  intro σ
  have h := congrFun (f.property σ) c
  change σ (f.val (L.scalarComponentEquiv D m σ c)) = _ at h
  rw [L.scalarClass_fixed D m hm σ c] at h
  exact h

/-- Residue-valued evaluation at the same component class. -/
def constantComponentEvaluation
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c : L.geometricComponentGroup D m) :
    L.invariantComponentAlgebra D m →ₐ[κ] κ :=
  scalarValuedDescent
    ((Pi.evalAlgHom κ (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
      (L.componentClassesEquiv D m c)).comp (L.invariantComponentAlgebra D m).val)
    (fun f => L.constantComponent_coefficient D m hm f _)

/-- Whole constant coordinates, indexed by the group, not an abstract replacement. -/
def constantComponentCoordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.invariantComponentAlgebra D m →ₐ[κ] (L.geometricComponentGroup D m → κ) where
  toFun f c := L.constantComponentEvaluation D m hm c f
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' f g := funext fun _ => map_add _ f g
  map_mul' f g := funext fun _ => map_mul _ f g
  commutes' a := funext fun c => (L.constantComponentEvaluation D m hm c).commutes a

/-- All coefficients are recovered through the scalar inclusion. -/
theorem constantComponentCoordinates_value
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponentGroup D m) :
    algebraMap κ (AlgebraicClosure κ) (L.constantComponentCoordinates D m hm f c) =
      f.val (L.componentClassesEquiv D m c) := scalarValuedDescent_apply _ _ _

/-- Every residue-valued function lifts to the same invariant algebra. -/
def constantComponentLift
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.geometricComponentGroup D m → κ) →ₐ[κ] L.invariantComponentAlgebra D m where
  toFun f := ⟨fun c => algebraMap κ (AlgebraicClosure κ) (f ((L.componentClassesEquiv D m).symm c)), by
    rw [L.invariantComponentAlgebra_mem]
    intro σ c
    rw [L.scalarClass_fixed D m hm σ c]
    exact σ.commutes _⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' f g := Subtype.ext (funext fun c => map_add _ _ _)
  map_mul' f g := Subtype.ext (funext fun c => map_mul _ _ _)
  commutes' a := Subtype.ext rfl

/-- Genuine constant coordinate equivalence, with both whole inverse laws. -/
def constantComponentAlgEquiv
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.invariantComponentAlgebra D m ≃ₐ[κ] (L.geometricComponentGroup D m → κ) :=
  AlgEquiv.ofAlgHom (L.constantComponentCoordinates D m hm)
    (L.constantComponentLift D m hm)
    (by
      apply AlgHom.ext
      intro f
      funext c
      apply (algebraMap κ (AlgebraicClosure κ)).injective
      rw [AlgHom.comp_apply, L.constantComponentCoordinates_value]
      change algebraMap κ (AlgebraicClosure κ) (f ((L.componentClassesEquiv D m).symm
        (L.componentClassesEquiv D m c))) = algebraMap κ (AlgebraicClosure κ) (f c)
      rw [Equiv.symm_apply_apply])
    (by
      apply AlgHom.ext
      intro f
      apply Subtype.ext
      funext c
      change algebraMap κ (AlgebraicClosure κ)
        (L.constantComponentCoordinates D m hm f ((L.componentClassesEquiv D m).symm c)) = f.val c
      rw [L.constantComponentCoordinates_value, Equiv.apply_symm_apply])

/-- The complete constant counit evaluates at the same identity. -/
theorem constantComponentCoordinates_counit
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (FiniteFunctionGroup.counit (k := κ) (C := L.geometricComponentGroup D m)).comp
      (L.constantComponentCoordinates D m hm) = L.invariantComponentCounit D m := by
  apply AlgHom.ext
  intro f
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  change algebraMap κ (AlgebraicClosure κ) (L.constantComponentCoordinates D m hm f 1) = _
  rw [L.constantComponentCoordinates_value, L.invariantComponentCounit_coefficient]
  rfl

/-- The complete constant inverse retains every inverse-class value. -/
theorem constantComponentCoordinates_inverse
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    (L.constantComponentCoordinates D m hm).comp (L.invariantComponentInverse D m).toAlgHom =
      (FiniteFunctionGroup.antipode (k := κ) (C := L.geometricComponentGroup D m)).comp
        (L.constantComponentCoordinates D m hm) := by
  apply AlgHom.ext
  intro f
  funext c
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  change algebraMap κ (AlgebraicClosure κ)
    (L.constantComponentCoordinates D m hm (L.invariantComponentInverse D m f) c) =
      algebraMap κ (AlgebraicClosure κ) (L.constantComponentCoordinates D m hm f c⁻¹)
  rw [L.constantComponentCoordinates_value, L.constantComponentCoordinates_value,
    L.invariantComponentInverse_coefficient, L.componentInverseClass_group]

/-- All product tensor values retain the class pair. -/
theorem constantComponentCoordinates_pair
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (c d : L.geometricComponentGroup D m) :
    algebraMap κ (AlgebraicClosure κ)
      (Algebra.TensorProduct.productMap
        ((Pi.evalAlgHom κ (fun _ : L.geometricComponentGroup D m => κ) c).comp (L.constantComponentCoordinates D m hm))
        ((Pi.evalAlgHom κ (fun _ : L.geometricComponentGroup D m => κ) d).comp (L.constantComponentCoordinates D m hm)) w) =
      L.componentProductCoordinateMap D m w
        (L.componentClassesEquiv D m c, L.componentClassesEquiv D m d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add w z hw hz => simp only [map_add, hw, hz, Pi.add_apply]
  | tmul f g =>
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, L.componentProductCoordinateMap_tmul]
    exact congrArg₂ (· * ·) (L.constantComponentCoordinates_value D m hm f c)
      (L.constantComponentCoordinates_value D m hm g d)

/-- Entire old comultiplication is the same constant finite-group multiplication. -/
theorem constantComponentCoordinates_product
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (c d : L.geometricComponentGroup D m) :
    (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom κ (fun _ : L.geometricComponentGroup D m => κ) c).comp (L.constantComponentCoordinates D m hm))
      ((Pi.evalAlgHom κ (fun _ : L.geometricComponentGroup D m => κ) d).comp (L.constantComponentCoordinates D m hm))).comp
        (L.invariantComponentComultiplication D m) =
      (Pi.evalAlgHom κ (fun _ : L.geometricComponentGroup D m => κ) (c*d)).comp
        (L.constantComponentCoordinates D m hm) := by
  apply AlgHom.ext
  intro f
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  rw [AlgHom.comp_apply, L.constantComponentCoordinates_pair,
    L.invariantComponentComultiplication_coefficient]
  change f.val (L.componentMulClass D m (L.componentClassesEquiv D m c)
    (L.componentClassesEquiv D m d)) =
    algebraMap κ (AlgebraicClosure κ) (L.constantComponentCoordinates D m hm f (c*d))
  rw [L.constantComponentCoordinates_value]
  simp only [componentMulClass, Equiv.symm_apply_apply]

/-- Same canonical reflection function becomes its constant label function. -/
theorem constantComponentCoordinates_reflection
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI := Classical.decEq (L.geometricComponentGroup D m)
    L.constantComponentCoordinates D m hm (L.invariantReflectionFunction D m j hj) =
      Pi.single (L.reflectionComponentElement D m j hj) 1 := by
  letI : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
  letI : DecidableEq (L.geometricComponents D m) := Classical.decEq _
  funext c
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  rw [L.constantComponentCoordinates_value]
  change Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ)
    (L.canonicalSourceReflectionClass D m j hj) 1 (L.componentClassesEquiv D m c) =
    algebraMap κ (AlgebraicClosure κ) (Pi.single (M := fun _ : L.geometricComponentGroup D m => κ)
      (L.reflectionComponentElement D m j hj) 1 c)
  by_cases hc : c = L.reflectionComponentElement D m j hj
  · subst c
    rw [L.reflectionComponentElement_class D m j hj]
    simp only [Pi.single_eq_same, map_one]
  · have he : L.componentClassesEquiv D m c ≠ L.canonicalSourceReflectionClass D m j hj := by
      intro h
      exact hc ((L.componentClassesEquiv D m).injective
        (h.trans (L.reflectionComponentElement_class D m j hj).symm))
    simp [hc, he]
end LocalDensityMass.BasedLattice
