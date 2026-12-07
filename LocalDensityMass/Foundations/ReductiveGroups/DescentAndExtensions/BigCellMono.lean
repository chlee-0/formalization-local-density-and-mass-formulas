import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DerivationTransport
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # The big cell multiplication is a monomorphism (background for Milne 17.61(a))

For a commutative `R`-bialgebra `H` and ideals `I₁, I₂`, let `μ* = (mk₁ ⊗ mk₂) ∘ Δ` be the
comorphism of multiplication `V(I₁) × V(I₂) → G`.
* `comp_bigCellComul_eq_mul`: for `g` out of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)`, the point `g ∘ μ*` is the
 convolution product of its two factor points.
* `eq_of_comp_bigCellComul_eq`, `epi_bigCellComul`: if multiplication of points killing `I₁` by
 points killing `I₂` is injective (for all value algebras), then `μ*` is an epimorphism.
* `mono_spec_bigCellComul`: then `Spec μ*` is a monomorphism of schemes (`Spec` is a right
 adjoint).
The injectivity premise is an explicit hypothesis here; `BigCellMonoUnipotentParabolic`
discharges it for `U(l⁻¹) × P(l)` from the intersection `U(l⁻¹) ∩ P(l) = e`.
-/

open CategoryTheory AlgebraicGeometry TensorProduct WithConv

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Points

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- For `g` out of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)`, the point `g ∘ μ*` of `G` is the convolution
product of the two factor points `g ∘ inl ∘ mk₁` and `g ∘ inr ∘ mk₂`. -/
theorem comp_bigCellComul_eq_mul (I₁ I₂ : Ideal H) {C : Type*} [CommRing C] [Algebra R C]
    (g : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] C) :
    toConv (g.comp (bigCellComul I₁ I₂)) =
      toConv ((g.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R I₁)) *
        toConv ((g.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R I₂)) := by
  have key : g.comp (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁)
      (Ideal.Quotient.mkₐ R I₂)) = (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map
          ((g.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R I₁))
          ((g.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R I₂))) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro x y
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [AlgHom.convMul_def, ofConv_toConv, ofConv_toConv, bigCellComul, ← AlgHom.comp_assoc, key,
    AlgHom.comp_assoc]

/-- **`μ*` is an epimorphism of `R`-algebras, given injectivity of multiplication on points.**
If, for every `C`, the product map from (points killing `I₁`) × (points killing `I₂`) to `G(C)`
is injective, then two `R`-algebra maps out of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)` that agree after `μ*` are
equal. -/
theorem eq_of_comp_bigCellComul_eq (I₁ I₂ : Ideal H) {C : Type*} [CommRing C] [Algebra R C]
    (hinj : ∀ a a' b b' : H →ₐ[R] C, (∀ x ∈ I₁, a x = 0) → (∀ x ∈ I₁, a' x = 0) →
      (∀ x ∈ I₂, b x = 0) → (∀ x ∈ I₂, b' x = 0) →
      toConv a * toConv b = toConv a' * toConv b' → a = a' ∧ b = b')
    (g₁ g₂ : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] C)
    (h : g₁.comp (bigCellComul I₁ I₂) = g₂.comp (bigCellComul I₁ I₂)) : g₁ = g₂ := by
  have hk₁ : ∀ (g : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] C), ∀ x ∈ I₁,
      ((g.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R I₁)) x = 0 := by
    intro g x hx
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hk₂ : ∀ (g : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] C), ∀ x ∈ I₂,
      ((g.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R I₂)) x = 0 := by
    intro g x hx
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hmul := (comp_bigCellComul_eq_mul I₁ I₂ g₁).symm.trans
    ((congrArg toConv h).trans (comp_bigCellComul_eq_mul I₁ I₂ g₂))
  obtain ⟨ha, hb⟩ := hinj _ _ _ _ (hk₁ g₁) (hk₁ g₂) (hk₂ g₁) (hk₂ g₂) hmul
  have hL : g₁.comp Algebra.TensorProduct.includeLeft = g₂.comp Algebra.TensorProduct.includeLeft :=
    Ideal.Quotient.algHom_ext R ha
  have hR : g₁.comp Algebra.TensorProduct.includeRight =
      g₂.comp Algebra.TensorProduct.includeRight :=
    Ideal.Quotient.algHom_ext R hb
  refine Algebra.TensorProduct.ext' fun x y ↦ ?_
  have hxy : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : H ⧸ I₂)) * ((1 : H ⧸ I₁) ⊗ₜ[R] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hxy, map_mul, map_mul]
  exact congrArg₂ (· * ·) (congrArg (fun φ : H ⧸ I₁ →ₐ[R] C ↦ φ x) hL)
    (congrArg (fun φ : H ⧸ I₂ →ₐ[R] C ↦ φ y) hR)

end Points

section Scheme

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [Bialgebra R H]

/-- **`μ*` is an epimorphism in `CommRingCat`**, given injectivity of multiplication on points
with values in every commutative `R`-algebra of the same universe. -/
theorem epi_bigCellComul (I₁ I₂ : Ideal H)
    (hinj : ∀ (C : Type u) [CommRing C] [Algebra R C] (a a' b b' : H →ₐ[R] C),
      (∀ x ∈ I₁, a x = 0) → (∀ x ∈ I₁, a' x = 0) → (∀ x ∈ I₂, b x = 0) →
      (∀ x ∈ I₂, b' x = 0) → toConv a * toConv b = toConv a' * toConv b' → a = a' ∧ b = b') :
    Epi (CommRingCat.ofHom (bigCellComul (R := R) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[R] (H ⧸ I₂))) := by
  constructor
  intro T f g e
  let : Algebra R T := (f.hom.comp (algebraMap R ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)))).toAlgebra
  have he : ∀ y : H, g.hom (bigCellComul I₁ I₂ y) = f.hom (bigCellComul I₁ I₂ y) := fun y ↦
    (congrArg (fun φ ↦ (CategoryTheory.ConcreteCategory.hom φ) y) e).symm
  have hfg : ∀ r : R, g.hom (algebraMap R ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) r) =
      f.hom (algebraMap R ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) r) := fun r ↦ by
    rw [← (bigCellComul (R := R) I₁ I₂).commutes r]
    exact he _
  let f' : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] T := { f.hom with commutes' := fun _ ↦ rfl }
  let g' : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] T := { g.hom with commutes' := fun r ↦ hfg r }
  have hfg' : f' = g' :=
    eq_of_comp_bigCellComul_eq I₁ I₂ (hinj T) f' g' (AlgHom.ext fun y ↦ (he y).symm)
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦
    congrArg (fun φ : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] T ↦ φ x) hfg')

/-- **Multiplication `V(I₁) × V(I₂) → G` is a monomorphism of schemes**, given injectivity of
multiplication on points. -/
theorem mono_spec_bigCellComul (I₁ I₂ : Ideal H)
    (hinj : ∀ (C : Type u) [CommRing C] [Algebra R C] (a a' b b' : H →ₐ[R] C),
      (∀ x ∈ I₁, a x = 0) → (∀ x ∈ I₁, a' x = 0) → (∀ x ∈ I₂, b x = 0) →
      (∀ x ∈ I₂, b' x = 0) → toConv a * toConv b = toConv a' * toConv b' → a = a' ∧ b = b') :
    Mono (Spec.map (CommRingCat.ofHom
      (bigCellComul (R := R) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[R] (H ⧸ I₂)))) := by
  have : Epi (CommRingCat.ofHom
      (bigCellComul (R := R) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[R] (H ⧸ I₂))) := epi_bigCellComul I₁ I₂ hinj
  have : Scheme.Spec.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
  exact (inferInstance : Mono (Scheme.Spec.map (CommRingCat.ofHom
    (bigCellComul (R := R) I₁ I₂ : H →+* (H ⧸ I₁) ⊗[R] (H ⧸ I₂))).op))

end Scheme

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
