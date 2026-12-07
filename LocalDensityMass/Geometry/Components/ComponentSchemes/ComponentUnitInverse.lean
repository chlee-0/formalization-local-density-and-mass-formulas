import LocalDensityMass.Foundations.FlatDescent.ResidueCoordinateDescent

/-! Unit and inversion on same descended component target.
The component group/action supplies values. No target group-scheme certificate.
Multiplication and full group-object laws remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
namespace LocalDensityMass
universe u

/-- A scalar-valued algebra map with scalar preimages descends literally.
The hypothesis is coefficient membership, not a descent certificate. -/
def scalarValuedDescent {k K B : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing B] [Algebra k B] (φ : B →ₐ[k] K)
    (h : ∀ b, ∃ a : k, algebraMap k K a = φ b) : B →ₐ[k] k where
  toFun b := Classical.choose (h b)
  map_zero' := (algebraMap k K).injective (by rw [Classical.choose_spec (h 0), map_zero, map_zero])
  map_one' := (algebraMap k K).injective (by rw [Classical.choose_spec (h 1), map_one, map_one])
  map_add' b c := (algebraMap k K).injective (by
    rw [Classical.choose_spec (h (b+c)), map_add, map_add,
      Classical.choose_spec (h b), Classical.choose_spec (h c)])
  map_mul' b c := (algebraMap k K).injective (by
    rw [Classical.choose_spec (h (b*c)), map_mul, map_mul,
      Classical.choose_spec (h b), Classical.choose_spec (h c)])
  commutes' a := (algebraMap k K).injective (by
    rw [Classical.choose_spec (h (algebraMap k B a)), φ.commutes]; rfl)

theorem scalarValuedDescent_apply {k K B : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing B] [Algebra k B] (φ : B →ₐ[k] K)
    (h : ∀ b, ∃ a : k, algebraMap k K a = φ b) (b : B) :
    algebraMap k K (scalarValuedDescent φ h b) = φ b := Classical.choose_spec (h b)

namespace BasedLattice
open IsLocalRing
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Identity class of same geometric component group. -/
def componentIdentityClass (m : ℕ) : L.geometricComponents D m := by
  letI := L.geometricGroupObject D m
  exact L.componentClassesEquiv D m 1

/-- Inverse on old classes, transported from the proved component group. -/
def componentInverseClass (m : ℕ) :
    L.geometricComponents D m ≃ L.geometricComponents D m := by
  letI := L.geometricGroupObject D m
  let e := L.componentClassesEquiv D m
  exact {
    toFun c := e ((e.symm c)⁻¹)
    invFun c := e ((e.symm c)⁻¹)
    left_inv c := by simp
    right_inv c := by simp }

theorem componentInverseClass_group (m : ℕ) (c : L.geometricComponentGroup D m) :
    letI := L.geometricGroupObject D m
    L.componentInverseClass D m (L.componentClassesEquiv D m c) =
      L.componentClassesEquiv D m c⁻¹ := by
  letI := L.geometricGroupObject D m
  exact congrArg (L.componentClassesEquiv D m)
    (congrArg Inv.inv ((L.componentClassesEquiv D m).symm_apply_apply c))

theorem componentInverseClass_identity (m : ℕ) :
    L.componentInverseClass D m (L.componentIdentityClass D m) =
      L.componentIdentityClass D m := by
  letI := L.geometricGroupObject D m
  rw [componentIdentityClass, componentInverseClass_group, inv_one]

/-- Same old scalar permutation preserves identity. -/
theorem componentIdentityClass_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.scalarComponentEquiv D m σ (L.componentIdentityClass D m) =
      L.componentIdentityClass D m := by
  letI := L.geometricGroupObject D m
  rw [componentIdentityClass, ← scalarComponentGroupEquiv_classes]
  exact congrArg (L.componentClassesEquiv D m)
    (L.scalarComponentMulEquiv D m σ).map_one

/-- Entire inverse-class permutation commutes with same scalar action. -/
theorem componentInverseClass_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (c : L.geometricComponents D m) :
    L.componentInverseClass D m (L.scalarComponentEquiv D m σ c) =
      L.scalarComponentEquiv D m σ (L.componentInverseClass D m c) := by
  letI := L.geometricGroupObject D m
  obtain ⟨g, rfl⟩ := (L.componentClassesEquiv D m).surjective c
  rw [← scalarComponentGroupEquiv_classes, componentInverseClass_group,
    componentInverseClass_group, ← scalarComponentGroupEquiv_classes]
  exact congrArg (L.componentClassesEquiv D m)
    ((L.scalarComponentMulEquiv D m σ).map_inv g).symm

/-- Literal split function-algebra inversion f(c)↦f(c⁻¹). -/
def splitComponentInverse (m : ℕ) :
    L.splitComponentAlgebra D m ≃ₐ[AlgebraicClosure κ]
      L.splitComponentAlgebra D m where
  toFun f c := f (L.componentInverseClass D m c)
  invFun f c := f (L.componentInverseClass D m c)
  left_inv f := by ext c; exact congrArg f ((L.componentInverseClass D m).left_inv c)
  right_inv f := by ext c; exact congrArg f ((L.componentInverseClass D m).right_inv c)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Every invariant function remains invariant under the inverse. -/
theorem invariantComponentInverse_mem (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    L.splitComponentInverse D m f.val ∈ L.invariantComponentAlgebra D m := by
  rw [invariantComponentAlgebra_mem]
  intro σ c
  change σ (f.val (L.componentInverseClass D m (L.scalarComponentEquiv D m σ c))) =
    f.val (L.componentInverseClass D m c)
  rw [componentInverseClass_scalar]
  exact congrFun (f.property σ) (L.componentInverseClass D m c)

/-- True κ-algebra inverse map on same invariant target. -/
def invariantComponentInverse (m : ℕ) :
    L.invariantComponentAlgebra D m ≃ₐ[κ] L.invariantComponentAlgebra D m where
  toFun f := ⟨L.splitComponentInverse D m f.val, L.invariantComponentInverse_mem D m f⟩
  invFun f := ⟨L.splitComponentInverse D m f.val, L.invariantComponentInverse_mem D m f⟩
  left_inv f := Subtype.ext ((L.splitComponentInverse D m).left_inv f.val)
  right_inv f := Subtype.ext ((L.splitComponentInverse D m).right_inv f.val)
  map_add' f g := Subtype.ext (map_add _ f.val g.val)
  map_mul' f g := Subtype.ext (map_mul _ f.val g.val)
  commutes' _ := Subtype.ext rfl

/-- Every invariant identity coefficient actually lies in κ. -/
theorem invariantComponent_identity_coefficient (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    ∃ a : κ, algebraMap κ (AlgebraicClosure κ) a = f.val (L.componentIdentityClass D m) := by
  apply SemilinearFunctions.fixed_scalar_range
  intro σ
  have h := congrFun (f.property σ) (L.componentIdentityClass D m)
  change σ (f.val (L.scalarComponentEquiv D m σ (L.componentIdentityClass D m))) = _ at h
  rw [componentIdentityClass_scalar] at h
  exact h

/-- κ-counit evaluates at same identity class. -/
def invariantComponentCounit (m : ℕ) : L.invariantComponentAlgebra D m →ₐ[κ] κ :=
  scalarValuedDescent
    ((Pi.evalAlgHom κ (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
      (L.componentIdentityClass D m)).comp (L.invariantComponentAlgebra D m).val)
    (L.invariantComponent_identity_coefficient D m)

theorem invariantComponentCounit_coefficient (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    algebraMap κ (AlgebraicClosure κ) (L.invariantComponentCounit D m f) =
      f.val (L.componentIdentityClass D m) := scalarValuedDescent_apply _ _ _

/-- Component unit morphism over κ. -/
def invariantComponentUnit (m : ℕ) :
    Spec (CommRingCat.of κ) ⟶ L.invariantComponentScheme D m :=
  Spec.map (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom)

/-- Component inversion is a scheme isomorphism. -/
def invariantComponentInverseIso (m : ℕ) :
    L.invariantComponentScheme D m ≅ L.invariantComponentScheme D m :=
  Scheme.Spec.mapIso (L.invariantComponentInverse D m).toRingEquiv.toCommRingCatIso.op

/-- Entire inverse coefficient law, retaining the function values. -/
theorem invariantComponentInverse_coefficient (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c : L.geometricComponents D m) :
    (L.invariantComponentInverse D m f).val c =
      f.val (L.componentInverseClass D m c) := rfl

/-- κ-counit is unchanged by the inverse. -/
theorem invariantComponentCounit_inverse (m : ℕ) :
    (L.invariantComponentCounit D m).comp
      (L.invariantComponentInverse D m).toAlgHom = L.invariantComponentCounit D m := by
  apply AlgHom.ext
  intro f
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  rw [AlgHom.comp_apply, invariantComponentCounit_coefficient,
    invariantComponentCounit_coefficient]
  change f.val (L.componentInverseClass D m (L.componentIdentityClass D m)) =
    f.val (L.componentIdentityClass D m)
  rw [componentInverseClass_identity]

/-- Unit structure law over κ. -/
theorem invariantComponentUnit_structure (m : ℕ) :
    L.invariantComponentUnit D m ≫ L.invariantComponentProjection D m = 𝟙 _ := by
  have h : (L.invariantComponentCounit D m).toRingHom.comp
      (algebraMap κ (L.invariantComponentAlgebra D m)) = RingHom.id κ := by
    apply RingHom.ext
    intro a; exact (L.invariantComponentCounit D m).commutes a
  let cr := CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom
  let kr := CommRingCat.ofHom (algebraMap κ (L.invariantComponentAlgebra D m))
  have hr : kr ≫ cr = 𝟙 (CommRingCat.of κ) := congrArg CommRingCat.ofHom h
  exact (Spec.map_comp kr cr).symm.trans
    ((congrArg (fun f => Spec.map f) hr).trans (Spec.map_id (CommRingCat.of κ)))

/-- Entire component inverse retains the κ projection. -/
theorem invariantComponentInverseIso_structure (m : ℕ) :
    (L.invariantComponentInverseIso D m).hom ≫ L.invariantComponentProjection D m =
      L.invariantComponentProjection D m := by
  have h : (L.invariantComponentInverse D m).toRingHom.comp
      (algebraMap κ (L.invariantComponentAlgebra D m)) =
      algebraMap κ (L.invariantComponentAlgebra D m) := by
    apply RingHom.ext
    intro a; exact (L.invariantComponentInverse D m).commutes a
  change Spec.map (CommRingCat.ofHom (L.invariantComponentInverse D m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap κ (L.invariantComponentAlgebra D m))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  rfl

/-- Target inverse is involutive as an entire scheme morphism. -/
theorem invariantComponentInverseIso_involutive (m : ℕ) :
    (L.invariantComponentInverseIso D m).hom ≫
      (L.invariantComponentInverseIso D m).hom = 𝟙 _ :=
  (L.invariantComponentInverseIso D m).hom_inv_id

/-- Target inverse fixes the entire unit morphism. -/
theorem invariantComponentUnit_inverse (m : ℕ) :
    L.invariantComponentUnit D m ≫ (L.invariantComponentInverseIso D m).hom =
      L.invariantComponentUnit D m := by
  have h := congrArg AlgHom.toRingHom (L.invariantComponentCounit_inverse D m)
  change Spec.map (CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (L.invariantComponentInverse D m).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

/-- Same K scalar recovery intertwines the entire invariant inverse on tensors. -/
theorem invariantScalarExtension_inverse (m : ℕ)
    (z : AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m) :
    L.invariantScalarExtensionEquiv D m
      (Algebra.TensorProduct.map (AlgHom.id κ (AlgebraicClosure κ))
        (L.invariantComponentInverse D m).toAlgHom z) =
      L.splitComponentInverse D m (L.invariantScalarExtensionEquiv D m z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a f =>
    ext c
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Full geometric unit diagram retains same identity class coefficient. -/
theorem invariantComponentUnit_geometric (m : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
      L.invariantComponentUnit D m =
      Spec.map (CommRingCat.ofHom (Pi.evalAlgHom (AlgebraicClosure κ)
        (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
        (L.componentIdentityClass D m)).toRingHom) ≫
      (L.invariantTargetGeometricIso D m).hom ≫ CategoryTheory.Limits.pullback.snd _ _ := by
  have h : (algebraMap κ (AlgebraicClosure κ)).comp
      (L.invariantComponentCounit D m).toRingHom =
      (Pi.evalAlgHom (AlgebraicClosure κ)
        (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
        (L.componentIdentityClass D m)).toRingHom.comp
          (L.invariantComponentAlgebra D m).val.toRingHom := by
    ext f; exact L.invariantComponentCounit_coefficient D m f
  let ar := CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))
  let cr := CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom
  let vr := CommRingCat.ofHom (L.invariantComponentAlgebra D m).val.toRingHom
  let er := CommRingCat.ofHom (Pi.evalAlgHom (AlgebraicClosure κ)
    (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
    (L.componentIdentityClass D m)).toRingHom
  have hr : cr ≫ ar = vr ≫ er := congrArg CommRingCat.ofHom h
  have hm : Spec.map ar ≫ Spec.map cr = Spec.map er ≫ Spec.map vr :=
    (Spec.map_comp cr ar).symm.trans
      ((congrArg (fun f => Spec.map f) hr).trans (Spec.map_comp vr er))
  have hp : (L.invariantTargetGeometricIso D m).hom ≫
      CategoryTheory.Limits.pullback.snd _ _ = Spec.map vr :=
    L.invariantTargetGeometricIso_snd D m
  exact hm.trans (congrArg (fun f => Spec.map er ≫ f) hp).symm

/-- The canonical reflected component's inverse class is itself. -/
theorem componentInverseClass_reflection [IsAdicComplete (maximalIdeal A) A]
    (m j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentInverseClass D m (L.canonicalSourceReflectionClass D m j hj) =
      L.canonicalSourceReflectionClass D m j hj := by
  letI := L.geometricGroupObject D m
  rw [← reflectionComponentElement_class, componentInverseClass_group]
  apply congrArg (L.componentClassesEquiv D m)
  have hm := L.reflectionComponentElement_mul_self D m j hj
  exact (inv_eq_iff_mul_eq_one).mpr hm

end BasedLattice
end LocalDensityMass
