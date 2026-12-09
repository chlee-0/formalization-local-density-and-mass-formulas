import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCoordinateOperations
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentMultiplication
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentUnitInverse

/-! Entire counit and antipode identities for same component operations.
No identity or group-scheme certificate is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Every tensor product coordinate retains both functions. -/
theorem componentProductCoordinateMap_tmul (m : ℕ)
    (f g : L.invariantComponentAlgebra D m) (c d : L.geometricComponents D m) :
    L.componentProductCoordinateMap D m (f ⊗ₜ[κ] g) (c,d) = f.val c * g.val d := by
  change L.componentProductScalarEquiv D m (1 ⊗ₜ[κ] (f ⊗ₜ[κ] g)) (c,d) = _
  rw [componentProductScalarEquiv_tmul, one_mul]

/-- Left identity law on same old component classes. -/
theorem componentMulClass_one_left (m : ℕ) (c : L.geometricComponents D m) :
    L.componentMulClass D m (L.componentIdentityClass D m) c = c := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  simp only [componentMulClass, componentIdentityClass,
    Equiv.symm_apply_apply, one_mul]

/-- Right identity law on same old component classes. -/
theorem componentMulClass_one_right (m : ℕ) (c : L.geometricComponents D m) :
    L.componentMulClass D m c (L.componentIdentityClass D m) = c := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  simp only [componentMulClass, componentIdentityClass,
    Equiv.symm_apply_apply, mul_one]

theorem componentMulClass_inv_left (m : ℕ) (c : L.geometricComponents D m) :
    L.componentMulClass D m (L.componentInverseClass D m c) c =
      L.componentIdentityClass D m := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  rw [componentInverseClass_group]
  simp only [componentMulClass, componentIdentityClass,
    Equiv.symm_apply_apply, inv_mul_cancel]

theorem componentMulClass_inv_right (m : ℕ) (c : L.geometricComponents D m) :
    L.componentMulClass D m c (L.componentInverseClass D m c) =
      L.componentIdentityClass D m := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  rw [componentInverseClass_group]
  simp only [componentMulClass, componentIdentityClass,
    Equiv.symm_apply_apply, mul_inv_cancel]

/-- Same counit followed by scalar inclusion. -/
def invariantComponentUnitEnd (m : ℕ) :
    L.invariantComponentAlgebra D m →ₐ[κ] L.invariantComponentAlgebra D m :=
  (Algebra.ofId κ (L.invariantComponentAlgebra D m)).comp
    (L.invariantComponentCounit D m)

theorem invariantComponentUnitEnd_coefficient (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    (L.invariantComponentUnitEnd D m f).val c =
      f.val (L.componentIdentityClass D m) :=
  L.invariantComponentCounit_coefficient D m f

/-- All tensor product operation values, using internally proved coordinates. -/
theorem invariantComponentProduct_operation (m : ℕ)
    (f g : L.invariantComponentAlgebra D m →ₐ[κ] L.invariantComponentAlgebra D m)
    (t s : L.geometricComponents D m → L.geometricComponents D m)
    (hf : ∀ b c, (f b).val c = b.val (t c)) (hg : ∀ b c, (g b).val c = b.val (s c))
    (w : L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)
    (c : L.geometricComponents D m) :
    (Algebra.TensorProduct.productMap f g w).val c =
      L.componentProductCoordinateMap D m w (t c,s c) :=
  ComponentCoordinate.productMap_coordinate (L.invariantComponentAlgebra D m).val
    (L.componentProductCoordinateMap D m) (L.componentProductCoordinateMap_tmul D m)
    f g t s hf hg w c

/-- Entire left counit law for same δ and ε. -/
theorem invariantComponentComultiplication_counit_left (m : ℕ) :
    (Algebra.TensorProduct.productMap (L.invariantComponentUnitEnd D m)
      (AlgHom.id κ (L.invariantComponentAlgebra D m))).comp
        (L.invariantComponentComultiplication D m) =
    AlgHom.id κ (L.invariantComponentAlgebra D m) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply]
  rw [invariantComponentProduct_operation L D m _ _
    (fun _ => L.componentIdentityClass D m) id
    (L.invariantComponentUnitEnd_coefficient D m) (fun _ _ => rfl),
    invariantComponentComultiplication_coefficient, id_eq, componentMulClass_one_left]
  rfl

/-- Entire right counit law for same δ and ε. -/
theorem invariantComponentComultiplication_counit_right (m : ℕ) :
    (Algebra.TensorProduct.productMap (AlgHom.id κ (L.invariantComponentAlgebra D m))
      (L.invariantComponentUnitEnd D m)).comp
        (L.invariantComponentComultiplication D m) =
    AlgHom.id κ (L.invariantComponentAlgebra D m) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply]
  rw [invariantComponentProduct_operation L D m _ _ id
    (fun _ => L.componentIdentityClass D m) (fun _ _ => rfl)
    (L.invariantComponentUnitEnd_coefficient D m),
    invariantComponentComultiplication_coefficient, id_eq, componentMulClass_one_right]
  rfl

/-- Entire left antipode cancellation for same δ and inverse. -/
theorem invariantComponentComultiplication_antipode_left (m : ℕ) :
    (Algebra.TensorProduct.productMap (L.invariantComponentInverse D m).toAlgHom
      (AlgHom.id κ (L.invariantComponentAlgebra D m))).comp
        (L.invariantComponentComultiplication D m) =
    L.invariantComponentUnitEnd D m := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply]
  rw [invariantComponentProduct_operation L D m _ _ (L.componentInverseClass D m) id
    (L.invariantComponentInverse_coefficient D m) (fun _ _ => rfl),
    invariantComponentComultiplication_coefficient, id_eq, componentMulClass_inv_left]
  exact (L.invariantComponentUnitEnd_coefficient D m f c).symm

/-- Entire right antipode cancellation for same δ and inverse. -/
theorem invariantComponentComultiplication_antipode_right (m : ℕ) :
    (Algebra.TensorProduct.productMap (AlgHom.id κ (L.invariantComponentAlgebra D m))
      (L.invariantComponentInverse D m).toAlgHom).comp
        (L.invariantComponentComultiplication D m) =
    L.invariantComponentUnitEnd D m := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext c
  rw [AlgHom.comp_apply]
  rw [invariantComponentProduct_operation L D m _ _ id (L.componentInverseClass D m)
    (fun _ _ => rfl) (L.invariantComponentInverse_coefficient D m),
    invariantComponentComultiplication_coefficient, id_eq, componentMulClass_inv_right]
  exact (L.invariantComponentUnitEnd_coefficient D m f c).symm

end LocalDensityMass.BasedLattice
