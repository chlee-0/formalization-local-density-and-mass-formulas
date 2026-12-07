import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentUnitInverse

/-! Two-factor scalar recovery from a one-factor equivalence.
No product scalar-recovery or descent certificate is supplied. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentProductScalar
universe u
variable {k K B C : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing B] [Algebra k B] [Fintype C] [DecidableEq C]

/-- Uncurrying of the finite function algebra. -/
def uncurry : (C → C → K) ≃ₐ[k] (C × C → K) where
  toFun f c := f c.1 c.2
  invFun f c d := f (c,d)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Entire product equivalence constructed from tensor associativity,
finite products and same one-factor scalar recovery. -/
def equiv (e : K ⊗[k] B ≃ₐ[K] (C → K)) :
    K ⊗[k] (B ⊗[k] B) ≃ₐ[k] (C × C → K) :=
  (Algebra.TensorProduct.assoc k k k K B B).symm |>.trans
    (Algebra.TensorProduct.congr (e.restrictScalars k) (AlgEquiv.refl : B ≃ₐ[k] B)) |>.trans
    (Algebra.TensorProduct.comm k (C → K) B) |>.trans
    (Algebra.TensorProduct.piRight k k B (fun _ : C => K)) |>.trans
    (AlgEquiv.piCongrRight (fun _ : C =>
      (Algebra.TensorProduct.comm k B K).trans (e.restrictScalars k))) |>.trans uncurry

/-- Every pure tensor coefficient retains both factor coordinates. -/
theorem equiv_tmul (e : K ⊗[k] B ≃ₐ[K] (C → K)) (a : K) (b d : B) (c c' : C) :
    equiv e (a ⊗ₜ[k] (b ⊗ₜ[k] d)) (c,c') =
      e (a ⊗ₜ[k] b) c * e (1 ⊗ₜ[k] d) c' := by
  change e ((e (a ⊗ₜ[k] b) c) ⊗ₜ[k] d) c' = _
  have h (x : K) : x ⊗ₜ[k] d = x • (1 ⊗ₜ[k] d) := by
    rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

/-- Same product recovery is genuinely K-linear, with scalar formula. -/
def fieldEquiv (e : K ⊗[k] B ≃ₐ[K] (C → K)) :
    K ⊗[k] (B ⊗[k] B) ≃ₐ[K] (C × C → K) where
  toRingEquiv := (equiv e).toRingEquiv
  commutes' a := by
    change equiv e (a ⊗ₜ[k] (1 ⊗ₜ[k] 1)) = _
    ext c
    rcases c with ⟨c,d⟩
    rw [equiv_tmul]
    have h : e (a ⊗ₜ[k] 1) = algebraMap K (C → K) a := e.commutes a
    have h1 : e (1 ⊗ₜ[k] (1 : B)) = 1 := e.map_one
    rw [h, h1]
    simp only [Pi.algebraMap_apply, Pi.one_apply, mul_one, Algebra.algebraMap_self]

/-- All product scalar coefficients are literal, including the outer scalar. -/
theorem fieldEquiv_tmul (e : K ⊗[k] B ≃ₐ[K] (C → K)) (a : K) (b d : B) (c c' : C) :
    fieldEquiv e (a ⊗ₜ[k] (b ⊗ₜ[k] d)) (c,c') =
      a * e (1 ⊗ₜ[k] b) c * e (1 ⊗ₜ[k] d) c' := by
  change equiv e (a ⊗ₜ[k] (b ⊗ₜ[k] d)) (c,c') = _
  rw [equiv_tmul]
  have h : a ⊗ₜ[k] b = a • (1 ⊗ₜ[k] b) := by
    rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

/-- Whole product scalar conjugacy follows from the one-factor
coefficient equations. No product action or descent certificate. -/
theorem fieldEquiv_scalar (e : K ⊗[k] B ≃ₐ[K] (C → K)) (σ : K ≃ₐ[k] K)
    (t : C → C) (h : ∀ b c, σ (e (1 ⊗ₜ[k] b) (t c)) = e (1 ⊗ₜ[k] b) c)
    (z : K ⊗[k] (B ⊗[k] B)) (c d : C) :
    fieldEquiv e (TensorFixedScalar.scalarEquiv σ z) (c,d) =
      σ (fieldEquiv e z (t c,t d)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, Pi.zero_apply]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx, hy]
    | tmul b b' =>
      rw [TensorFixedScalar.scalarEquiv_tmul, fieldEquiv_tmul, fieldEquiv_tmul,
        map_mul, map_mul, h, h]

/-- Preimages along an injective algebra map give a lift with
all algebra laws. Source consumers construct every preimage. -/
def liftThrough {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (i : S →ₐ[k] T) (hi : Function.Injective i)
    (f : R →ₐ[k] T) (h : ∀ r, ∃ s, i s = f r) : R →ₐ[k] S where
  toFun r := Classical.choose (h r)
  map_zero' := hi (by rw [Classical.choose_spec (h 0), map_zero, map_zero])
  map_one' := hi (by rw [Classical.choose_spec (h 1), map_one, map_one])
  map_add' r s := hi (by rw [Classical.choose_spec (h (r+s)), map_add, map_add,
    Classical.choose_spec (h r), Classical.choose_spec (h s)])
  map_mul' r s := hi (by rw [Classical.choose_spec (h (r*s)), map_mul, map_mul,
    Classical.choose_spec (h r), Classical.choose_spec (h s)])
  commutes' a := hi (by rw [Classical.choose_spec (h (algebraMap k R a)), f.commutes, i.commutes])

theorem liftThrough_apply {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (i : S →ₐ[k] T) (hi : Function.Injective i)
    (f : R →ₐ[k] T) (h : ∀ r, ∃ s, i s = f r) (r : R) :
    i (liftThrough i hi f h r) = f r := Classical.choose_spec (h r)

omit [Fintype C] [DecidableEq C] in
/-- Whole scalar-extension square is determined by invariant tensor
coefficients. The source constructs this coefficient equation. -/
theorem tensorExtension_square {S D : Type u} [CommRing S] [Algebra k S]
    (e : K ⊗[k] S ≃ₐ[K] (C → K)) (e' : K ⊗[k] B ≃ₐ[K] (D → K))
    (δ : B →ₐ[k] S) (t : C → D)
    (h : ∀ b c, e (1 ⊗ₜ[k] δ b) c = e' (1 ⊗ₜ[k] b) (t c))
    (z : K ⊗[k] B) (c : C) :
    e (Algebra.TensorProduct.map (AlgHom.id k K) δ z) c = e' z (t c) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have h₁ : a ⊗ₜ[k] δ b = a • (1 ⊗ₜ[k] δ b) := by
      rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
    have h₂ : a ⊗ₜ[k] b = a • (1 ⊗ₜ[k] b) := by
      rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]
    rw [h₁, h₂, map_smul, map_smul]
    change a * e (1 ⊗ₜ[k] δ b) c = a * e' (1 ⊗ₜ[k] b) (t c)
    rw [h]

end LocalDensityMass.ComponentProductScalar
