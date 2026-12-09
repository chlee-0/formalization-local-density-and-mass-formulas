import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentSplitCoordinateFieldChange

/-! Common closure embeddings and entire tensor comparisons. Scalar
contraction reflects coordinate preimages without perfection or a
multiplicative retraction. No embedding/descent/model certificate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentClosureScalar
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def baseAlgebra : Algebra k (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K)).toAlgebra

/-- Embedding of the same old closure into the new field closure. -/
def embedding :
    letI := baseAlgebra (k := k) (K := K)
    AlgebraicClosure k →ₐ[k] AlgebraicClosure K := by
  letI := baseAlgebra (k := k) (K := K)
  exact IsAlgClosed.lift

def oldClosureAlgebra : Algebra (AlgebraicClosure k) (AlgebraicClosure K) :=
  by
    letI := baseAlgebra (k := k) (K := K)
    exact (embedding (k := k) (K := K)).toAlgebra

theorem embedding_injective :
    letI := baseAlgebra (k := k) (K := K)
    Function.Injective (embedding (k := k) (K := K)) := by
  letI := baseAlgebra (k := k) (K := K)
  exact (embedding (k := k) (K := K)).injective

theorem embedding_commutes (a : k) :
    letI := baseAlgebra (k := k) (K := K)
    embedding (k := k) (K := K) (algebraMap k (AlgebraicClosure k) a) =
      algebraMap K (AlgebraicClosure K) (algebraMap k K a) :=
  by
    letI := baseAlgebra (k := k) (K := K)
    exact (embedding (k := k) (K := K)).commutes a

theorem baseTower :
    letI := baseAlgebra (k := k) (K := K)
    letI : SMul k (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
    IsScalarTower k K (AlgebraicClosure K) := by
  letI := baseAlgebra (k := k) (K := K)
  letI : SMul k (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul K (AlgebraicClosure K) := Algebra.toSMul
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl

theorem oldClosureTower :
    letI := baseAlgebra (k := k) (K := K)
    letI := oldClosureAlgebra (k := k) (K := K)
    letI : SMul k (AlgebraicClosure K) := Algebra.toSMul
    letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
    letI : SMul (AlgebraicClosure k) (AlgebraicClosure K) := Algebra.toSMul
    IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := by
  letI := baseAlgebra (k := k) (K := K)
  letI := oldClosureAlgebra (k := k) (K := K)
  letI : SMul k (AlgebraicClosure K) := Algebra.toSMul
  letI : SMul k (AlgebraicClosure k) := Algebra.toSMul
  letI : SMul (AlgebraicClosure k) (AlgebraicClosure K) := Algebra.toSMul
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact ((embedding (k := k) (K := K)).commutes x).symm

section Towers
variable {E : Type u} [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
variable {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
local instance rightB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightS : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Entire right field fibre is recovered in the common closure. -/
def rightCancel : E ⊗[K] (B ⊗[k] K) ≃ₐ[E] E ⊗[k] B :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E)
    (Algebra.TensorProduct.commRight k K B).symm).trans
      (Algebra.TensorProduct.cancelBaseChange k K E E B)

theorem rightCancel_tmul (a : E) (b : B) (x : K) :
    rightCancel (k := k) (K := K) (a ⊗ₜ[K] (b ⊗ₜ[k] x)) =
      (algebraMap K E x * a) ⊗ₜ[k] b := by
  change Algebra.TensorProduct.cancelBaseChange k K E E B (a ⊗ₜ[K] (x ⊗ₜ[k] b)) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]

/-- All coefficients and the whole coordinate map commute with tensor cancellation. -/
theorem rightCancel_natural (φ : B →ₐ[k] S) (z : E ⊗[K] (B ⊗[k] K)) :
    rightCancel (k := k) (K := K)
      (ComponentSplitField.scalarMap (K := E) (ComponentAffineField.coordinateMap K φ) z) =
      ComponentSplitField.scalarMap (K := E) φ (rightCancel (k := k) (K := K) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b x =>
      change rightCancel (k := k) (K := K) (a ⊗ₜ[K] (φ b ⊗ₜ[k] x)) = _
      rw [rightCancel_tmul, rightCancel_tmul]
      rfl
end Towers

section Extend
variable {J E B S C R : Type u} [Field J] [Field E]
  [Algebra k J] [Algebra k E] [Algebra J E] [IsScalarTower k J E]
  [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
  [CommRing C] [Algebra J C] [CommRing R] [Algebra J R]

/-- Genuine whole tensor equivalence extending an ordinary old geometric equivalence. -/
def extend (e : J ⊗[k] B ≃ₐ[J] C) : E ⊗[k] B ≃ₐ[E] E ⊗[J] C :=
  (Algebra.TensorProduct.cancelBaseChange k J E E B).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e)

theorem extend_tmul (e : J ⊗[k] B ≃ₐ[J] C) (a : E) (b : B) :
    extend (E := E) e (a ⊗ₜ[k] b) = a ⊗ₜ[J] e (1 ⊗ₜ[k] b) := by
  change Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
    ((Algebra.TensorProduct.cancelBaseChange k J E E B).symm (a ⊗ₜ[k] b)) = _
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  rfl

/-- Entire old scalar square extends, retaining every coordinate. -/
theorem extend_square (e : J ⊗[k] B ≃ₐ[J] C) (s : J ⊗[k] S ≃ₐ[J] R)
    (φ : B →ₐ[k] S) (θ : C →ₐ[J] R)
    (h : s.toAlgHom.comp (ComponentSplitField.scalarMap (K := J) φ) = θ.comp e.toAlgHom)
    (z : E ⊗[k] B) :
    extend (E := E) s (ComponentSplitField.scalarMap (K := E) φ z) =
      ComponentSplitField.scalarMap (K := E) θ (extend (E := E) e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change extend (E := E) s (a ⊗ₜ[k] φ b) = _
    rw [extend_tmul, extend_tmul]
    change a ⊗ₜ[J] s (1 ⊗ₜ[k] φ b) = a ⊗ₜ[J] θ (e (1 ⊗ₜ[k] b))
    exact congrArg (fun r => a ⊗ₜ[J] r) (AlgHom.congr_fun h (1 ⊗ₜ[k] b))
end Extend

/-- Linear scalar contraction commutes with every algebra map. -/
theorem contraction_map {E B S : Type u} [Field E] [Algebra k E]
    [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (ell : E →ₗ[k] k) (φ : B →ₐ[k] S) (z : E ⊗[k] B) :
    φ (GeometricIdempotent.contraction ell z) =
      GeometricIdempotent.contraction ell (ComponentSplitField.scalarMap (K := E) φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change φ (ell a • b) = ell a • φ b
    exact map_smul φ _ _

/-- Dual retraction reflects entire coordinate preimages for arbitrary
field extensions, without perfectness/Galois or a ring-map retraction premise. -/
theorem preimage_of_tensor {E B S : Type u} [Field E] [Algebra k E]
    [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (φ : B →ₐ[k] S) (s : S) (z : E ⊗[k] B)
    (hz : ComponentSplitField.scalarMap (K := E) φ z = 1 ⊗ₜ[k] s) :
    ∃ b : B, φ b = s := by
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one k (show (1 : E) ≠ 0 from one_ne_zero)
  refine ⟨GeometricIdempotent.contraction ell z, ?_⟩
  rw [contraction_map, hz, GeometricIdempotent.contraction_tmul, hell, one_smul]

/-- Flat field tensors preserve the whole coordinate injection. -/
theorem rightFieldMap_injective {B S : Type u} [CommRing B] [Algebra k B]
    [CommRing S] [Algebra k S] (φ : B →ₐ[k] S) (hi : Function.Injective φ) :
    Function.Injective (ComponentAffineField.coordinateMap K φ) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := K) φ.toLinearMap hi

end LocalDensityMass.ComponentClosureScalar
