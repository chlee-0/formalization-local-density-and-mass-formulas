import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellMono
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Translation pairs for the big cell (background for Milne 17.61(a))

For a commutative `R`-Hopf algebra `H` and `R`-points `u, p : H → R`:
* `leftTranslation u = u ⋆ id` and `rightTranslation p = id ⋆ p` are the comorphisms of
  `g ↦ u g` and `g ↦ g p`; on points `x ∘ λ_u = u ⋆ x` and `x ∘ ρ_p = x ⋆ p`
  (`comp_leftTranslation`, `comp_rightTranslation`); they are automorphisms with inverses given by
  the convolution inverses `u ∘ S` (Mathlib `AlgHom.convGroup` on `R`-points).
* Under the explicit hypotheses `TranslationStable I₁ I₂`, the translations descend to an
  automorphism `bigCellTranslation` of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)` with
  `σ ∘ μ* = μ* ∘ (λ_u ∘ ρ_p)` (`bigCellTranslation_comp_bigCellComul`).
* Every `R`-point `e` is moved to `ε ⊗ ε` by such a pair (`exists_bigCellTranslation_eq_counit`);
  `exists_bigCell_translationPair` packages this in the form of the smoothness criterion.
`BigCellTranslationsUnipotentParabolic` discharges `TranslationStable` for `U(l⁻¹)` and `P(l)`.
-/

open WithConv TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section Translations

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- An `R`-point of `G = Spec H`, viewed with values in an `R`-algebra `C`. -/
noncomputable def scalarPoint {C : Type*} [CommRing C] [Algebra R C] (u : H →ₐ[R] R) :
    H →ₐ[R] C :=
  (Algebra.ofId R C).comp u

theorem comp_scalarPoint {C D : Type*} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]
    (x : C →ₐ[R] D) (u : H →ₐ[R] R) : x.comp (scalarPoint (C := C) u) = scalarPoint u := by
  ext h
  simp [scalarPoint]

theorem scalarPoint_mul {C : Type*} [CommRing C] [Algebra R C] (u v : H →ₐ[R] R) :
    toConv (scalarPoint (C := C) (toConv u * toConv v).ofConv) =
      toConv (scalarPoint (C := C) u) * toConv (scalarPoint v) := by
  rw [scalarPoint, AlgHom.comp_convMul_distrib, toConv_ofConv]
  rfl

theorem scalarPoint_one {C : Type*} [CommRing C] [Algebra R C] :
    toConv (scalarPoint (C := C) (1 : WithConv (H →ₐ[R] R)).ofConv) = 1 := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [scalarPoint, AlgHom.convOne_def]

theorem scalarPoint_self (u : H →ₐ[R] R) : scalarPoint (C := R) u = u := by
  ext h
  simp [scalarPoint]

/-- Left translation `x ↦ u·x` on `G`, as the comorphism `λ_u = (u ⋆ id)`. -/
noncomputable def leftTranslation (u : H →ₐ[R] R) : H →ₐ[R] H :=
  (toConv (scalarPoint (C := H) u) * toConv (AlgHom.id R H)).ofConv

/-- Right translation `x ↦ x·p` on `G`, as the comorphism `ρ_p = (id ⋆ p)`. -/
noncomputable def rightTranslation (p : H →ₐ[R] R) : H →ₐ[R] H :=
  (toConv (AlgHom.id R H) * toConv (scalarPoint (C := H) p)).ofConv

/-- On points: `x ∘ λ_u = u ⋆ x`. -/
theorem comp_leftTranslation {C : Type*} [CommRing C] [Algebra R C] (x : H →ₐ[R] C)
    (u : H →ₐ[R] R) :
    toConv (x.comp (leftTranslation u)) = toConv (scalarPoint (C := C) u) * toConv x := by
  rw [leftTranslation, AlgHom.comp_convMul_distrib, toConv_ofConv, comp_scalarPoint,
    AlgHom.comp_id]

/-- On points: `x ∘ ρ_p = x ⋆ p`. -/
theorem comp_rightTranslation {C : Type*} [CommRing C] [Algebra R C] (x : H →ₐ[R] C)
    (p : H →ₐ[R] R) :
    toConv (x.comp (rightTranslation p)) = toConv x * toConv (scalarPoint (C := C) p) := by
  rw [rightTranslation, AlgHom.comp_convMul_distrib, toConv_ofConv, comp_scalarPoint,
    AlgHom.comp_id]

theorem leftTranslation_comp (u v : H →ₐ[R] R) :
    (leftTranslation u).comp (leftTranslation v) =
      leftTranslation (toConv v * toConv u).ofConv := by
  apply WithConv.toConv_injective
  rw [comp_leftTranslation, leftTranslation, toConv_ofConv, leftTranslation, toConv_ofConv,
    scalarPoint_mul, mul_assoc]

theorem rightTranslation_comp (p q : H →ₐ[R] R) :
    (rightTranslation p).comp (rightTranslation q) =
      rightTranslation (toConv p * toConv q).ofConv := by
  apply WithConv.toConv_injective
  rw [comp_rightTranslation, rightTranslation, toConv_ofConv, rightTranslation, toConv_ofConv,
    scalarPoint_mul, mul_assoc]

theorem leftTranslation_one :
    leftTranslation (1 : WithConv (H →ₐ[R] R)).ofConv = AlgHom.id R H := by
  apply WithConv.toConv_injective
  rw [leftTranslation, toConv_ofConv, scalarPoint_one, one_mul]

theorem rightTranslation_one :
    rightTranslation (1 : WithConv (H →ₐ[R] R)).ofConv = AlgHom.id R H := by
  apply WithConv.toConv_injective
  rw [rightTranslation, toConv_ofConv, scalarPoint_one, mul_one]

/-- Left translation as an automorphism (inverse: translation by `u⁻¹ = u ∘ S`). -/
noncomputable def leftTranslationEquiv (u : H →ₐ[R] R) : H ≃ₐ[R] H :=
  AlgEquiv.ofAlgHom (leftTranslation u) (leftTranslation (toConv u)⁻¹.ofConv)
    (by rw [leftTranslation_comp, toConv_ofConv, inv_mul_cancel, leftTranslation_one])
    (by rw [leftTranslation_comp, toConv_ofConv, mul_inv_cancel, leftTranslation_one])

/-- Right translation as an automorphism. -/
noncomputable def rightTranslationEquiv (p : H →ₐ[R] R) : H ≃ₐ[R] H :=
  AlgEquiv.ofAlgHom (rightTranslation p) (rightTranslation (toConv p)⁻¹.ofConv)
    (by rw [rightTranslation_comp, toConv_ofConv, mul_inv_cancel, rightTranslation_one])
    (by rw [rightTranslation_comp, toConv_ofConv, inv_mul_cancel, rightTranslation_one])

end Translations

section BigCell

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] (I₁ I₂ : Ideal H)

/-- Stability hypotheses: left translation by an `R`-point killing `I₁` preserves `I₁`, and the
inverse of such a point kills `I₁` (and the same on the right for `I₂`). -/
structure TranslationStable : Prop where
  left : ∀ u : H →ₐ[R] R, (∀ x ∈ I₁, u x = 0) → ∀ x ∈ I₁, leftTranslation u x ∈ I₁
  left_inv : ∀ u : H →ₐ[R] R, (∀ x ∈ I₁, u x = 0) → ∀ x ∈ I₁, (toConv u)⁻¹.ofConv x = 0
  right : ∀ p : H →ₐ[R] R, (∀ x ∈ I₂, p x = 0) → ∀ x ∈ I₂, rightTranslation p x ∈ I₂
  right_inv : ∀ p : H →ₐ[R] R, (∀ x ∈ I₂, p x = 0) → ∀ x ∈ I₂, (toConv p)⁻¹.ofConv x = 0

variable {I₁ I₂}

/-- Left translation descended to `H ⧸ I₁`. -/
noncomputable def leftTranslationQuot (hs : TranslationStable (R := R) I₁ I₂) (u : H →ₐ[R] R)
    (hu : ∀ x ∈ I₁, u x = 0) : H ⧸ I₁ →ₐ[R] H ⧸ I₁ :=
  Ideal.quotientMapₐ I₁ (leftTranslation u) fun x hx ↦ hs.left u hu x hx

/-- Right translation descended to `H ⧸ I₂`. -/
noncomputable def rightTranslationQuot (hs : TranslationStable (R := R) I₁ I₂) (p : H →ₐ[R] R)
    (hp : ∀ x ∈ I₂, p x = 0) : H ⧸ I₂ →ₐ[R] H ⧸ I₂ :=
  Ideal.quotientMapₐ I₂ (rightTranslation p) fun x hx ↦ hs.right p hp x hx

theorem leftTranslationQuot_comp_mk (hs : TranslationStable (R := R) I₁ I₂) (u : H →ₐ[R] R)
    (hu : ∀ x ∈ I₁, u x = 0) :
    (leftTranslationQuot hs u hu).comp (Ideal.Quotient.mkₐ R I₁) =
      (Ideal.Quotient.mkₐ R I₁).comp (leftTranslation u) :=
  AlgHom.ext fun _ ↦ rfl

theorem rightTranslationQuot_comp_mk (hs : TranslationStable (R := R) I₁ I₂) (p : H →ₐ[R] R)
    (hp : ∀ x ∈ I₂, p x = 0) :
    (rightTranslationQuot hs p hp).comp (Ideal.Quotient.mkₐ R I₂) =
      (Ideal.Quotient.mkₐ R I₂).comp (rightTranslation p) :=
  AlgHom.ext fun _ ↦ rfl

/-- Left translation on `H ⧸ I₁` as an automorphism. -/
noncomputable def leftTranslationQuotEquiv (hs : TranslationStable (R := R) I₁ I₂)
    (u : H →ₐ[R] R) (hu : ∀ x ∈ I₁, u x = 0) : (H ⧸ I₁) ≃ₐ[R] (H ⧸ I₁) :=
  AlgEquiv.ofAlgHom (leftTranslationQuot hs u hu)
    (leftTranslationQuot hs (toConv u)⁻¹.ofConv (hs.left_inv u hu))
    (Ideal.Quotient.algHom_ext R (by
      rw [AlgHom.comp_assoc, leftTranslationQuot_comp_mk, ← AlgHom.comp_assoc,
        leftTranslationQuot_comp_mk, AlgHom.comp_assoc, leftTranslation_comp, toConv_ofConv,
        inv_mul_cancel, leftTranslation_one]
      rfl))
    (Ideal.Quotient.algHom_ext R (by
      rw [AlgHom.comp_assoc, leftTranslationQuot_comp_mk, ← AlgHom.comp_assoc,
        leftTranslationQuot_comp_mk, AlgHom.comp_assoc, leftTranslation_comp, toConv_ofConv,
        mul_inv_cancel, leftTranslation_one]
      rfl))

/-- Right translation on `H ⧸ I₂` as an automorphism. -/
noncomputable def rightTranslationQuotEquiv (hs : TranslationStable (R := R) I₁ I₂)
    (p : H →ₐ[R] R) (hp : ∀ x ∈ I₂, p x = 0) : (H ⧸ I₂) ≃ₐ[R] (H ⧸ I₂) :=
  AlgEquiv.ofAlgHom (rightTranslationQuot hs p hp)
    (rightTranslationQuot hs (toConv p)⁻¹.ofConv (hs.right_inv p hp))
    (Ideal.Quotient.algHom_ext R (by
      rw [AlgHom.comp_assoc, rightTranslationQuot_comp_mk, ← AlgHom.comp_assoc,
        rightTranslationQuot_comp_mk, AlgHom.comp_assoc, rightTranslation_comp, toConv_ofConv,
        mul_inv_cancel, rightTranslation_one]
      rfl))
    (Ideal.Quotient.algHom_ext R (by
      rw [AlgHom.comp_assoc, rightTranslationQuot_comp_mk, ← AlgHom.comp_assoc,
        rightTranslationQuot_comp_mk, AlgHom.comp_assoc, rightTranslation_comp, toConv_ofConv,
        inv_mul_cancel, rightTranslation_one]
      rfl))

/-- The translation `(x, y) ↦ (u x, y p)` of `V(I₁) × V(I₂)`. -/
noncomputable def bigCellTranslation (hs : TranslationStable (R := R) I₁ I₂) (u p : H →ₐ[R] R)
    (hu : ∀ x ∈ I₁, u x = 0) (hp : ∀ x ∈ I₂, p x = 0) :
    ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) ≃ₐ[R] ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)) :=
  Algebra.TensorProduct.congr (leftTranslationQuotEquiv hs u hu) (rightTranslationQuotEquiv hs p hp)

/-- The two-sided translation `g ↦ u g p` of `G`. -/
noncomputable def twoSidedTranslation (u p : H →ₐ[R] R) : H ≃ₐ[R] H :=
  (rightTranslationEquiv p).trans (leftTranslationEquiv u)

variable (I₁ I₂) in
/-- The universal point of the first factor, `inl ∘ mk₁ : H → (H ⧸ I₁) ⊗[R] (H ⧸ I₂)`. -/
noncomputable def bigCellInl : H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂) :=
  (Algebra.TensorProduct.includeLeft (R := R) (S := R) (B := H ⧸ I₂)).comp
    (Ideal.Quotient.mkₐ R I₁)

variable (I₁ I₂) in
/-- The universal point of the second factor, `inr ∘ mk₂`. -/
noncomputable def bigCellInr : H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂) :=
  (Algebra.TensorProduct.includeRight (R := R) (A := H ⧸ I₁)).comp (Ideal.Quotient.mkₐ R I₂)

variable (I₁ I₂) in
/-- `μ* = (inl ∘ mk₁) ⋆ (inr ∘ mk₂)`. -/
theorem toConv_bigCellComul :
    toConv (bigCellComul (R := R) I₁ I₂) =
      toConv (bigCellInl (R := R) I₁ I₂) * toConv (bigCellInr (R := R) I₁ I₂) := by
  have h := comp_bigCellComul_eq_mul I₁ I₂ (AlgHom.id R ((H ⧸ I₁) ⊗[R] (H ⧸ I₂)))
  rw [bigCellInl, bigCellInr]
  simpa only [AlgHom.id_comp] using h

theorem bigCellTranslation_comp_inl (hs : TranslationStable (R := R) I₁ I₂) (u p : H →ₐ[R] R)
    (hu : ∀ x ∈ I₁, u x = 0) (hp : ∀ x ∈ I₂, p x = 0) :
    (bigCellTranslation hs u p hu hp).toAlgHom.comp (bigCellInl I₁ I₂) =
      (bigCellInl I₁ I₂).comp (leftTranslation u) := AlgHom.ext fun y ↦ by
  simp [bigCellInl, bigCellTranslation, leftTranslationQuotEquiv, rightTranslationQuotEquiv,
    leftTranslationQuot, rightTranslationQuot]
  rfl

theorem bigCellTranslation_comp_inr (hs : TranslationStable (R := R) I₁ I₂) (u p : H →ₐ[R] R)
    (hu : ∀ x ∈ I₁, u x = 0) (hp : ∀ x ∈ I₂, p x = 0) :
    (bigCellTranslation hs u p hu hp).toAlgHom.comp (bigCellInr I₁ I₂) =
      (bigCellInr I₁ I₂).comp (rightTranslation p) := AlgHom.ext fun y ↦ by
  simp [bigCellInr, bigCellTranslation, leftTranslationQuotEquiv, rightTranslationQuotEquiv,
    leftTranslationQuot, rightTranslationQuot]
  rfl

/-- **Compatibility**: `σ ∘ μ* = μ* ∘ τ` for the translation pair of `(u, p)`. -/
theorem bigCellTranslation_comp_bigCellComul (hs : TranslationStable (R := R) I₁ I₂)
    (u p : H →ₐ[R] R) (hu : ∀ x ∈ I₁, u x = 0) (hp : ∀ x ∈ I₂, p x = 0) (x : H) :
    bigCellTranslation hs u p hu hp (bigCellComul I₁ I₂ x) =
      bigCellComul I₁ I₂ (twoSidedTranslation u p x) := by
  have hL : toConv ((bigCellTranslation hs u p hu hp).toAlgHom.comp (bigCellComul I₁ I₂)) =
      (toConv (scalarPoint (C := (H ⧸ I₁) ⊗[R] (H ⧸ I₂)) u) * toConv (bigCellInl I₁ I₂)) *
        (toConv (bigCellInr I₁ I₂) *
          toConv (scalarPoint (C := (H ⧸ I₁) ⊗[R] (H ⧸ I₂)) p)) := by
    rw [show bigCellComul (R := R) I₁ I₂ =
        (toConv (bigCellInl (R := R) I₁ I₂) * toConv (bigCellInr I₁ I₂)).ofConv by
      rw [← toConv_bigCellComul], AlgHom.comp_convMul_distrib]
    simp only [toConv_ofConv]
    rw [bigCellTranslation_comp_inl, bigCellTranslation_comp_inr, comp_leftTranslation,
      comp_rightTranslation]
  have key : (bigCellTranslation hs u p hu hp).toAlgHom.comp (bigCellComul I₁ I₂) =
      ((bigCellComul I₁ I₂).comp (leftTranslation u)).comp (rightTranslation p) := by
    apply WithConv.toConv_injective
    rw [hL, comp_rightTranslation, comp_leftTranslation, toConv_bigCellComul]
    exact (mul_assoc (_ : WithConv (H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂))) _ _).symm.trans
      (congrArg (fun z : WithConv (H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂)) ↦ z * _)
        (mul_assoc (_ : WithConv (H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂))) _ _))
  exact congrArg (fun φ : H →ₐ[R] (H ⧸ I₁) ⊗[R] (H ⧸ I₂) ↦ φ x) key

/-- **Transitivity**: every `R`-point `e` of `V(I₁) × V(I₂)` is carried to the identity point
`ε ⊗ ε` by a translation pair (take `u = (e ∘ inl ∘ mk₁)⁻¹`, `p = (e ∘ inr ∘ mk₂)⁻¹`). -/
theorem exists_bigCellTranslation_eq_counit (hs : TranslationStable (R := R) I₁ I₂)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := R) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := R) x = 0)
    (e : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] R) :
    ∃ (u p : H →ₐ[R] R) (hu : ∀ x ∈ I₁, u x = 0) (hp : ∀ x ∈ I₂, p x = 0),
      ∀ y, e (bigCellTranslation hs u p hu hp y) = bigCellCounit I₁ I₂ h₁ h₂ y := by
  have ha : ∀ x ∈ I₁, (e.comp (bigCellInl I₁ I₂)) x = 0 := fun x hx ↦ by
    simp [bigCellInl, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hb : ∀ x ∈ I₂, (e.comp (bigCellInr I₁ I₂)) x = 0 := fun x hx ↦ by
    simp [bigCellInr, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  refine ⟨(toConv (e.comp (bigCellInl I₁ I₂)))⁻¹.ofConv,
    (toConv (e.comp (bigCellInr I₁ I₂)))⁻¹.ofConv, hs.left_inv _ ha, hs.right_inv _ hb, ?_⟩
  have hcL : (bigCellCounit I₁ I₂ h₁ h₂).comp (bigCellInl I₁ I₂) =
      (1 : WithConv (H →ₐ[R] R)).ofConv := by
    ext x
    simp [bigCellCounit, bigCellInl, quotientCounit_mk, AlgHom.convOne_def]
  have hcR : (bigCellCounit I₁ I₂ h₁ h₂).comp (bigCellInr I₁ I₂) =
      (1 : WithConv (H →ₐ[R] R)).ofConv := by
    ext x
    simp [bigCellCounit, bigCellInr, quotientCounit_mk, AlgHom.convOne_def]
  set σ := bigCellTranslation hs _ _ (hs.left_inv _ ha) (hs.right_inv _ hb)
  have hL : (e.comp σ.toAlgHom).comp (bigCellInl I₁ I₂) =
      (bigCellCounit I₁ I₂ h₁ h₂).comp (bigCellInl I₁ I₂) := by
    rw [hcL]
    apply WithConv.toConv_injective
    rw [AlgHom.comp_assoc, bigCellTranslation_comp_inl, ← AlgHom.comp_assoc,
      comp_leftTranslation, scalarPoint_self, toConv_ofConv, toConv_ofConv]
    exact inv_mul_cancel _
  have hR : (e.comp σ.toAlgHom).comp (bigCellInr I₁ I₂) =
      (bigCellCounit I₁ I₂ h₁ h₂).comp (bigCellInr I₁ I₂) := by
    rw [hcR]
    apply WithConv.toConv_injective
    rw [AlgHom.comp_assoc, bigCellTranslation_comp_inr, ← AlgHom.comp_assoc,
      comp_rightTranslation, scalarPoint_self, toConv_ofConv, toConv_ofConv]
    exact mul_inv_cancel _
  have hL' : (e.comp σ.toAlgHom).comp Algebra.TensorProduct.includeLeft =
      (bigCellCounit I₁ I₂ h₁ h₂).comp Algebra.TensorProduct.includeLeft :=
    Ideal.Quotient.algHom_ext R hL
  have hR' : (e.comp σ.toAlgHom).comp Algebra.TensorProduct.includeRight =
      (bigCellCounit I₁ I₂ h₁ h₂).comp Algebra.TensorProduct.includeRight :=
    Ideal.Quotient.algHom_ext R hR
  have hEq : e.comp σ.toAlgHom = bigCellCounit I₁ I₂ h₁ h₂ := by
    refine Algebra.TensorProduct.ext' fun x y ↦ ?_
    have hxy : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : H ⧸ I₂)) * ((1 : H ⧸ I₁) ⊗ₜ[R] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hxy, map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg (fun φ : H ⧸ I₁ →ₐ[R] R ↦ φ x) hL')
      (congrArg (fun φ : H ⧸ I₂ →ₐ[R] R ↦ φ y) hR')
  exact fun y ↦ congrArg (fun φ : _ →ₐ[R] R ↦ φ y) hEq

/-- **Translation pairs for the big cell** in the form used by the translation criterion
`formallySmooth_of_isSmoothAt_of_translations`: for every `R`-point `e` of `V(I₁) × V(I₂)` there are
ring automorphisms `τ` of `H` and `σ` of `(H ⧸ I₁) ⊗[R] (H ⧸ I₂)` with `σ ∘ μ* = μ* ∘ τ` and
`e ∘ σ = ε ⊗ ε`. -/
theorem exists_bigCell_translationPair (hs : TranslationStable (R := R) I₁ I₂)
    (h₁ : ∀ x ∈ I₁, Coalgebra.counit (R := R) x = 0)
    (h₂ : ∀ x ∈ I₂, Coalgebra.counit (R := R) x = 0)
    (e : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) →ₐ[R] R) :
    ∃ (τ : H ≃+* H) (σ : (H ⧸ I₁) ⊗[R] (H ⧸ I₂) ≃+* (H ⧸ I₁) ⊗[R] (H ⧸ I₂)),
      (∀ x, σ (bigCellComul I₁ I₂ x) = bigCellComul I₁ I₂ (τ x)) ∧
        ∀ y, e (σ y) = bigCellCounit I₁ I₂ h₁ h₂ y := by
  obtain ⟨u, p, hu, hp, he⟩ := exists_bigCellTranslation_eq_counit hs h₁ h₂ e
  exact ⟨(twoSidedTranslation u p).toRingEquiv, (bigCellTranslation hs u p hu hp).toRingEquiv,
    bigCellTranslation_comp_bigCellComul hs u p hu hp, he⟩

end BigCell

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
