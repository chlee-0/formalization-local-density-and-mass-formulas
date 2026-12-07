import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCoassociativity

/-! Coordinate groups from entire algebraic counit, antipode and
coassociativity equations. Source consumers supply the proved equations. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentAlgebra
universe u
variable {k B T U : Type u} [CommRing k] [CommRing B] [Algebra k B]
  [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

/-- Whole tensor evaluation commutes with scalar-algebra maps. -/
theorem productMap_postcompose (φ : T →ₐ[k] U) (f g : B →ₐ[k] T) :
    φ.comp (Algebra.TensorProduct.productMap f g) =
      Algebra.TensorProduct.productMap (φ.comp f) (φ.comp g) := by
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b d => simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul]

/-- Literal associator intertwines both whole triple evaluations. -/
theorem productMap_associator (f g h : B →ₐ[k] T) :
    (Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) h).comp
      (Algebra.TensorProduct.assoc k k k B B B).symm.toAlgHom =
    Algebra.TensorProduct.productMap f (Algebra.TensorProduct.productMap g h) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul d t =>
      change Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) h
        ((Algebra.TensorProduct.assoc k k k B B B).symm (b ⊗ₜ[k] (d ⊗ₜ[k] t))) = _
      rw [Algebra.TensorProduct.assoc_symm_tmul]
      simp only [Algebra.TensorProduct.productMap_apply_tmul, mul_assoc]

/-- Entire left iteration uses the literal tensor map. -/
theorem productMap_leftIterate (δ : B →ₐ[k] B ⊗[k] B) (f g h : B →ₐ[k] T) :
    Algebra.TensorProduct.productMap ((Algebra.TensorProduct.productMap f g).comp δ) h =
    (Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) h).comp
      (Algebra.TensorProduct.map δ (AlgHom.id k B)) := by
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add, hx, hy]
  | tmul b d => simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.TensorProduct.productMap_apply_tmul]

/-- Entire right iteration uses the same tensor associator. -/
theorem productMap_rightIterate (δ : B →ₐ[k] B ⊗[k] B) (f g h : B →ₐ[k] T) :
    Algebra.TensorProduct.productMap f ((Algebra.TensorProduct.productMap g h).comp δ) =
    ((Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) h).comp
      (Algebra.TensorProduct.assoc k k k B B B).symm.toAlgHom).comp
        (Algebra.TensorProduct.map (AlgHom.id k B) δ) := by
  rw [productMap_associator]
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add, hx, hy]
  | tmul b d => simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.TensorProduct.productMap_apply_tmul]

def pointOne (ε : B →ₐ[k] k) : B →ₐ[k] T := (Algebra.ofId k T).comp ε

def pointMul (δ : B →ₐ[k] B ⊗[k] B) (f g : B →ₐ[k] T) : B →ₐ[k] T :=
  (Algebra.TensorProduct.productMap f g).comp δ

def pointInv (S : B →ₐ[k] B) (f : B →ₐ[k] T) : B →ₐ[k] T := f.comp S

theorem pointOne_postcompose (ε : B →ₐ[k] k) (φ : T →ₐ[k] U) :
    φ.comp (pointOne (T := T) ε) = pointOne (T := U) ε := by
  apply AlgHom.ext
  intro b
  exact φ.commutes (ε b)

theorem pointMul_postcompose (δ : B →ₐ[k] B ⊗[k] B)
    (φ : T →ₐ[k] U) (f g : B →ₐ[k] T) :
    φ.comp (pointMul δ f g) = pointMul δ (φ.comp f) (φ.comp g) := by
  simp only [pointMul, ← AlgHom.comp_assoc, productMap_postcompose]

/-- Entire coassociativity gives coordinate-point associativity. -/
theorem pointMul_assoc (δ : B →ₐ[k] B ⊗[k] B)
    (hδ : (Algebra.TensorProduct.map δ (AlgHom.id k B)).comp δ =
      (Algebra.TensorProduct.assoc k k k B B B).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k B) δ).comp δ))
    (f g h : B →ₐ[k] T) : pointMul δ (pointMul δ f g) h = pointMul δ f (pointMul δ g h) := by
  simp only [pointMul, productMap_leftIterate, productMap_rightIterate, AlgHom.comp_assoc]
  rw [hδ]

/-- Group of maps into every scalar algebra, including zero algebras.
The explicit inputs are the entire algebra-map equations, not a point/group hypothesis. -/
def groupStructure (δ : B →ₐ[k] B ⊗[k] B) (ε : B →ₐ[k] k) (S : B →ₐ[k] B)
    (hL : (Algebra.TensorProduct.productMap (pointOne (T := B) ε) (AlgHom.id k B)).comp δ = AlgHom.id k B)
    (hR : (Algebra.TensorProduct.productMap (AlgHom.id k B) (pointOne (T := B) ε)).comp δ = AlgHom.id k B)
    (hS : (Algebra.TensorProduct.productMap S (AlgHom.id k B)).comp δ = pointOne (T := B) ε)
    (hδ : (Algebra.TensorProduct.map δ (AlgHom.id k B)).comp δ =
      (Algebra.TensorProduct.assoc k k k B B B).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k B) δ).comp δ)) : Group (B →ₐ[k] T) where
  one := pointOne ε
  mul := pointMul δ
  inv := pointInv S
  mul_assoc := pointMul_assoc δ hδ
  one_mul f := by
    change (Algebra.TensorProduct.productMap (pointOne ε) f).comp δ = f
    have h := congrArg (fun z => f.comp z) hL
    simpa only [← AlgHom.comp_assoc, productMap_postcompose, pointOne_postcompose,
      AlgHom.comp_id, AlgHom.id_comp] using h
  mul_one f := by
    change (Algebra.TensorProduct.productMap f (pointOne ε)).comp δ = f
    have h := congrArg (fun z => f.comp z) hR
    simpa only [← AlgHom.comp_assoc, productMap_postcompose, pointOne_postcompose,
      AlgHom.comp_id, AlgHom.id_comp] using h
  inv_mul_cancel f := by
    change (Algebra.TensorProduct.productMap (f.comp S) f).comp δ = pointOne ε
    have h := congrArg (fun z => f.comp z) hS
    simpa only [← AlgHom.comp_assoc, productMap_postcompose, pointOne_postcompose,
      AlgHom.comp_id, AlgHom.id_comp] using h

end LocalDensityMass.ComponentAlgebra
