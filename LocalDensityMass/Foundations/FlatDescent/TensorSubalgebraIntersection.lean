import LocalDensityMass.Foundations.FiniteGroups.FiniteCoordinateSubcomodule

/-! Both tensor inclusion images intersect in the tensor square of
the same subspace. Retractions are linear only. No algebra retraction is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorSubalgebraIntersection
universe u
variable {k A C : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing C] [Algebra k C]

def retraction (B : Subalgebra k A) : A →ₗ[k] B := B.toSubmodule.subtype.leftInverse

theorem retraction_apply (B : Subalgebra k A) (b : B) : retraction B b.val = b :=
  LinearMap.leftInverse_apply_of_inj B.toSubmodule.ker_subtype b

/-- The both-factor coordinate inclusion is injective. -/
theorem square_injective (B : Subalgebra k A) :
    Function.Injective (Algebra.TensorProduct.map B.val B.val) := by
  have h : Function.LeftInverse (TensorProduct.map (retraction B) (retraction B))
      (Algebra.TensorProduct.map B.val B.val) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      change retraction B x.val ⊗ₜ[k] retraction B y.val = x ⊗ₜ[k] y
      rw [retraction_apply, retraction_apply]
  exact h.injective

/-- Two one-factor inclusion images construct a both-factor
preimage, without finite dimension or a multiplicative retraction. -/
theorem preimage_of_both_images (B : Subalgebra k A) (z : A ⊗[k] A)
    (hL : z ∈ FiniteCoordinateSubcomodule.tensorImage B.toSubmodule)
    (hR : TensorProduct.comm k A A z ∈ FiniteCoordinateSubcomodule.tensorImage B.toSubmodule) :
    ∃ w : B ⊗[k] B, Algebra.TensorProduct.map B.val B.val w = z := by
  let p : A →ₗ[k] A := B.toSubmodule.subtype.comp (retraction B)
  have hp (b : B) : p b.val = b.val := congrArg Subtype.val (retraction_apply B b)
  have hleft : TensorProduct.map p LinearMap.id z = z := by
    clear hR
    obtain ⟨w, rfl⟩ := hL
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b a =>
      change p b.val ⊗ₜ[k] a = b.val ⊗ₜ[k] a
      rw [hp]
  have hright : TensorProduct.map LinearMap.id p z = z := by
    apply (TensorProduct.comm k A A).injective
    have he : TensorProduct.comm k A A (TensorProduct.map LinearMap.id p z) =
        TensorProduct.map p LinearMap.id (TensorProduct.comm k A A z) := by
      clear hL hR hleft
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => rfl
    rw [he]
    obtain ⟨w, hw⟩ := hR
    rw [← hw]
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b a =>
      change p b.val ⊗ₜ[k] a = b.val ⊗ₜ[k] a
      rw [hp]
  refine ⟨TensorProduct.map (retraction B) (retraction B) z, ?_⟩
  calc
    Algebra.TensorProduct.map B.val B.val (TensorProduct.map (retraction B) (retraction B) z) =
        TensorProduct.map LinearMap.id p (TensorProduct.map p LinearMap.id z) := by
      clear hL hR hleft hright
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => rfl
    _ = z := by rw [hleft, hright]

theorem slice_map_left (f : A →ₗ[k] C) (φ : A →ₗ[k] k) (z : A ⊗[k] A) :
    FiniteCoordinateSubcomodule.slice φ (TensorProduct.map f LinearMap.id z) =
      f (FiniteCoordinateSubcomodule.slice φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      FiniteCoordinateSubcomodule.slice_tmul, map_smul]

theorem map_comm (f : A →ₗ[k] C) (z : A ⊗[k] A) :
    TensorProduct.map f LinearMap.id (TensorProduct.comm k A A z) =
      TensorProduct.comm k A C (TensorProduct.map LinearMap.id f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- Equalizer equations on both entire tensor factors recover a true tensor
square preimage. The subalgebra is the equalizer, not a factor model. -/
theorem preimage_of_equalizer (B : Subalgebra k A) (f g : A →ₐ[k] C)
    (hB : ∀ a, a ∈ B ↔ f a = g a) (z : A ⊗[k] A)
    (hL : Algebra.TensorProduct.map f (AlgHom.id k A) z =
      Algebra.TensorProduct.map g (AlgHom.id k A) z)
    (hR : Algebra.TensorProduct.map (AlgHom.id k A) f z =
      Algebra.TensorProduct.map (AlgHom.id k A) g z) :
    ∃! w : B ⊗[k] B, Algebra.TensorProduct.map B.val B.val w = z := by
  have himage (w : A ⊗[k] A)
      (hw : TensorProduct.map f.toLinearMap LinearMap.id w =
        TensorProduct.map g.toLinearMap LinearMap.id w) :
      w ∈ FiniteCoordinateSubcomodule.tensorImage B.toSubmodule := by
    apply FiniteCoordinateSubcomodule.mem_tensorImage_of_slices
    intro φ
    apply (hB _).mpr
    have he := congrArg (FiniteCoordinateSubcomodule.slice φ) hw
    rw [slice_map_left, slice_map_left] at he
    exact he
  have hl : TensorProduct.map f.toLinearMap LinearMap.id z =
      TensorProduct.map g.toLinearMap LinearMap.id z := hL
  have hr : TensorProduct.map LinearMap.id f.toLinearMap z =
      TensorProduct.map LinearMap.id g.toLinearMap z := hR
  obtain ⟨w, hw⟩ := preimage_of_both_images B z (himage z hl)
    (himage (TensorProduct.comm k A A z) (by rw [map_comm, map_comm, hr]))
  exact ⟨w, hw, fun _ hv => square_injective B (hv.trans hw.symm)⟩

end LocalDensityMass.TensorSubalgebraIntersection
