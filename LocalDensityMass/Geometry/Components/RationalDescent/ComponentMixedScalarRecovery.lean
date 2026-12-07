import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCounitAntipode

/-! Mixed-factor scalar recovery, needed for the triple tensor. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentMixedScalar
universe u
variable {k K B D C E : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] [Fintype C] [DecidableEq C]

/-- Literal uncurrying with different factor indices. -/
def uncurry : (C → E → K) ≃ₐ[k] (C × E → K) where
  toFun f c := f c.1 c.2
  invFun f c d := f (c,d)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Constructed mixed tensor equivalence from two factor equivalences. -/
def equiv (e : K ⊗[k] B ≃ₐ[K] (C → K)) (e' : K ⊗[k] D ≃ₐ[K] (E → K)) :
    K ⊗[k] (B ⊗[k] D) ≃ₐ[k] (C × E → K) :=
  (Algebra.TensorProduct.assoc k k k K B D).symm |>.trans
    (Algebra.TensorProduct.congr (e.restrictScalars k) (AlgEquiv.refl : D ≃ₐ[k] D)) |>.trans
    (Algebra.TensorProduct.comm k (C → K) D) |>.trans
    (Algebra.TensorProduct.piRight k k D (fun _ : C => K)) |>.trans
    (AlgEquiv.piCongrRight (fun _ : C =>
      (Algebra.TensorProduct.comm k D K).trans (e'.restrictScalars k))) |>.trans uncurry

theorem equiv_tmul (e : K ⊗[k] B ≃ₐ[K] (C → K)) (e' : K ⊗[k] D ≃ₐ[K] (E → K))
    (a : K) (b : B) (d : D) (c : C) (c' : E) :
    equiv e e' (a ⊗ₜ[k] (b ⊗ₜ[k] d)) (c,c') =
      e (a ⊗ₜ[k] b) c * e' (1 ⊗ₜ[k] d) c' := by
  change e' ((e (a ⊗ₜ[k] b) c) ⊗ₜ[k] d) c' = _
  have h : e (a ⊗ₜ[k] b) c ⊗ₜ[k] d =
      e (a ⊗ₜ[k] b) c • (1 ⊗ₜ[k] d) := by
    rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

/-- Mixed comparison is genuinely K-linear. -/
def fieldEquiv (e : K ⊗[k] B ≃ₐ[K] (C → K)) (e' : K ⊗[k] D ≃ₐ[K] (E → K)) :
    K ⊗[k] (B ⊗[k] D) ≃ₐ[K] (C × E → K) where
  toRingEquiv := (equiv e e').toRingEquiv
  commutes' a := by
    change equiv e e' (a ⊗ₜ[k] (1 ⊗ₜ[k] 1)) = _
    ext p
    rcases p with ⟨c,d⟩
    rw [equiv_tmul]
    have h : e (a ⊗ₜ[k] 1) = algebraMap K (C → K) a := e.commutes a
    have h1 : e' (1 ⊗ₜ[k] (1 : D)) = 1 := e'.map_one
    rw [h,h1]
    simp only [Pi.algebraMap_apply, Pi.one_apply, mul_one, Algebra.algebraMap_self]

omit [Fintype C] [DecidableEq C] in
/-- Whole coefficient inclusion from any scalar recovery. -/
def coordinateMap (e : K ⊗[k] B ≃ₐ[K] (C → K)) : B →ₐ[k] (C → K) :=
  (e.restrictScalars k).toAlgHom.comp Algebra.TensorProduct.includeRight

omit [Fintype C] [DecidableEq C] in
theorem coordinateMap_injective (e : K ⊗[k] B ≃ₐ[K] (C → K)) :
    Function.Injective (coordinateMap e) :=
  e.injective.comp TensorFixedScalar.includeRight_injective

end LocalDensityMass.ComponentMixedScalar

namespace LocalDensityMass.ComponentCoordinate
universe u
variable {k K B R S C D E : Type u} [CommRing k] [CommRing K] [Algebra k K]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Entire tensor-map coefficient square for mixed factor coordinates. -/
theorem tensorMap_coordinate (j : B →ₐ[k] (C → K))
    (jR : R →ₐ[k] (D → K)) (jS : S →ₐ[k] (E → K))
    (χ : B ⊗[k] B →ₐ[k] (C × C → K))
    (χ' : R ⊗[k] S →ₐ[k] (D × E → K))
    (hχ : ∀ b d c c', χ (b ⊗ₜ[k] d) (c,c') = j b c * j d c')
    (hχ' : ∀ r s c c', χ' (r ⊗ₜ[k] s) (c,c') = jR r c * jS s c')
    (f : B →ₐ[k] R) (g : B →ₐ[k] S) (t : D → C) (s : E → C)
    (hf : ∀ b c, jR (f b) c = j b (t c)) (hg : ∀ b c, jS (g b) c = j b (s c))
    (w : B ⊗[k] B) (c : D) (d : E) :
    χ' (Algebra.TensorProduct.map f g w) (c,d) = χ w (t c,s d) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b b' => rw [Algebra.TensorProduct.map_tmul, hχ', hf, hg, hχ]

/-- Entire associator coordinate law for literal right-associated tensors. -/
theorem assocSymm_coordinate (j : B →ₐ[k] (C → K))
    (χ : B ⊗[k] B →ₐ[k] (C × C → K))
    (χ' : (B ⊗[k] B) ⊗[k] B →ₐ[k] ((C × C) × C → K))
    (hχ : ∀ b d c c', χ (b ⊗ₜ[k] d) (c,c') = j b c * j d c')
    (hχ' : ∀ w b c d t, χ' (w ⊗ₜ[k] b) ((c,d),t) = χ w (c,d) * j b t)
    (b : B) (w : B ⊗[k] B) (c d t : C) :
    χ' ((Algebra.TensorProduct.assoc k k k B B B).symm (b ⊗ₜ[k] w)) ((c,d),t) =
      j b c * χ w (d,t) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, Pi.zero_apply, mul_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx, hy, mul_add]
  | tmul b' b'' => rw [Algebra.TensorProduct.assoc_symm_tmul, hχ', hχ, hχ, mul_assoc]

/-- Entire right iterated tensor-map coefficient law. -/
theorem rightIterate_coordinate (j : B →ₐ[k] (C → K))
    (χ : B ⊗[k] B →ₐ[k] (C × C → K))
    (χ' : (B ⊗[k] B) ⊗[k] B →ₐ[k] ((C × C) × C → K))
    (hχ : ∀ b d c c', χ (b ⊗ₜ[k] d) (c,c') = j b c * j d c')
    (hχ' : ∀ w b c d t, χ' (w ⊗ₜ[k] b) ((c,d),t) = χ w (c,d) * j b t)
    (δ : B →ₐ[k] B ⊗[k] B) (p : C → C → C)
    (hδ : ∀ b c d, χ (δ b) (c,d) = j b (p c d))
    (w : B ⊗[k] B) (c d t : C) :
    χ' ((Algebra.TensorProduct.assoc k k k B B B).symm
      (Algebra.TensorProduct.map (AlgHom.id k B) δ w)) ((c,d),t) = χ w (c,p d t) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b b' =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, assocSymm_coordinate j χ χ' hχ hχ', hδ, hχ]

end LocalDensityMass.ComponentCoordinate
