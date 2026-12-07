import LocalDensityMass.Geometry.Smoothening.QuadraticDualNumberTangent
import LocalDensityMass.Geometry.Smoothening.OrthogonalTangentRank

/-! The whole quadratic derivative kernel is counted using alternating coordinates, WITH diagonal zero, in every characteristic. -/
noncomputable section
open Module Matrix
open scoped TensorProduct
namespace LocalDensityMass.QuadraticTangentRank
universe u
variable (K : Type u) [Field K] (r : ℕ)

def alternating : Submodule K (Matrix (Fin r) (Fin r) K) where
  carrier := {S | S.transpose = -S ∧ ∀ i, S i i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro S T ⟨hS,dS⟩ ⟨hT,dT⟩
    exact ⟨by rw [transpose_add,hS,hT,neg_add],fun i => by simp [dS i,dT i]⟩
  smul_mem' := by
    rintro c S ⟨hS,dS⟩
    exact ⟨by rw [transpose_smul,hS,smul_neg],fun i => by simp [dS i]⟩

/-- Alternating laws for the existing characteristic-free fill definition. -/
theorem fill_alternating (f : OrthogonalTangentRank.UpperIndex r → K) :
    OrthogonalTangentRank.fill K r f ∈ alternating K r := by
  constructor
  · apply Matrix.ext
    intro i j
    change OrthogonalTangentRank.fill K r f j i = -OrthogonalTangentRank.fill K r f i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [OrthogonalTangentRank.fill,hij,not_lt_of_ge hij.le]
    · simp [OrthogonalTangentRank.fill]
    · simp [OrthogonalTangentRank.fill,hji,not_lt_of_ge hji.le]
  · intro i
    simp [OrthogonalTangentRank.fill]

def upperEquiv : alternating K r ≃ₗ[K] (OrthogonalTangentRank.UpperIndex r → K) where
  toFun S p := S.val ⟨p.2.val,lt_trans p.2.isLt p.1.isLt⟩ p.1
  invFun f := ⟨OrthogonalTangentRank.fill K r f,fill_alternating K r f⟩
  left_inv S := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    have hs := congrArg (fun M : Matrix (Fin r) (Fin r) K => M i j) S.property.1
    change S.val j i = -S.val i j at hs
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [OrthogonalTangentRank.fill,hij]
    · simp [OrthogonalTangentRank.fill,S.property.2 i]
    · simp [OrthogonalTangentRank.fill,hji,not_lt_of_ge hji.le,hs]
  right_inv f := by
    funext p
    rcases p with ⟨j,i⟩
    change OrthogonalTangentRank.fill K r f (⟨i.val,lt_trans i.isLt j.isLt⟩ : Fin r) j = f ⟨j,i⟩
    have h : (⟨i.val,lt_trans i.isLt j.isLt⟩ : Fin r) < j := i.isLt
    simp [OrthogonalTangentRank.fill,h]
  map_add' S T := by funext p; rfl
  map_smul' c S := by funext p; rfl

theorem alternating_finrank : Module.finrank K (alternating K r) = r*(r-1)/2 := by
  rw [(upperEquiv K r).finrank_eq,Module.finrank_pi,OrthogonalTangentRank.upperIndex_card]

variable {V : Type u} [AddCommGroup V] [Module K V] (b : Basis (Fin r) K V)

/-- Bilinear diagonal vanishing is exactly alternating matrix data.
The reverse implication uses a submodule, not cancellation by two. -/
theorem bilinear_self_zero_iff (B : LinearMap.BilinForm K V) :
    (∀ x, B x x = 0) ↔ LinearMap.BilinForm.toMatrix b B ∈ alternating K r := by
  constructor
  · intro h
    refine ⟨?_,fun i => by simpa using h (b i)⟩
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix_apply]
    have he := h (b i+b j)
    simp only [map_add,LinearMap.add_apply,h,zero_add,add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  · rintro ⟨hs,hd⟩
    have hflip : B.flip = -B := by
      apply (LinearMap.BilinForm.toMatrix b).injective
      apply Matrix.ext
      intro i j
      have he := congrArg (fun S : Matrix (Fin r) (Fin r) K => S i j) hs
      simpa only [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.flip,
        LinearMap.BilinForm.flip_apply,LinearMap.neg_apply,Matrix.transpose_apply,
        Matrix.neg_apply] using he
    have hxy (x y : V) : B y x = -B x y :=
      congrArg (fun C : LinearMap.BilinForm K V => C x y) hflip
    let Z : Submodule K V :=
      { carrier := {x | B x x = 0}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          change B (x+y) (x+y) = 0
          change B x x = 0 at hx
          change B y y = 0 at hy
          simp only [map_add,LinearMap.add_apply,hx,hy,zero_add,add_zero]
          rw [hxy x y,neg_add_cancel]
        smul_mem' := by
          intro c x hx
          change B (c • x) (c • x) = 0
          change B x x = 0 at hx
          simp only [map_smul,LinearMap.smul_apply,hx,smul_zero] }
    have hZ : (⊤ : Submodule K V) ≤ Z := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change B (b i) (b i) = 0
      simpa only [LinearMap.BilinForm.toMatrix_apply] using hd i
    exact fun x => hZ (Submodule.mem_top)

variable (Q : QuadraticForm K V)

theorem derivative_kernel_iff (N : Matrix (Fin r) (Fin r) K) :
    (∀ x, Q.polarBilin x (Matrix.toLin b b N x) = 0) ↔
      LinearMap.BilinForm.toMatrix b Q.polarBilin * N ∈ alternating K r := by
  have h := bilinear_self_zero_iff K r b (LinearMap.BilinForm.compRight Q.polarBilin (Matrix.toLin b b N))
  rw [LinearMap.BilinForm.toMatrix_compRight,LinearMap.toMatrix_toLin] at h
  simpa only [LinearMap.BilinForm.compRight_apply] using h

/-- Multiplication by the polar matrix retains the whole kernel. -/
def kernelAlternatingEquiv (hQ : Q.polarBilin.Nondegenerate) :
    LinearMap.ker (QuadraticOrthogonal.identityQuadraticDerivativeLinear b Q) ≃ₗ[K]
      alternating K r := by
  let G := LinearMap.BilinForm.toMatrix b Q.polarBilin
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hQ)
  exact
    { toFun := fun N => ⟨G*N.val,(derivative_kernel_iff K r b Q N.val).mp
        (fun x => congrFun N.property x)⟩
      invFun := fun S => ⟨G⁻¹*S.val,by
        apply funext
        intro x
        have h : G*(G⁻¹*S.val) ∈ alternating K r := by
          rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv G hdet,Matrix.one_mul]
          exact S.property
        exact (derivative_kernel_iff K r b Q _).mpr h x⟩
      left_inv := fun N => by
        apply Subtype.ext
        change G⁻¹*(G*N.val) = N.val
        rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul G hdet,Matrix.one_mul]
      right_inv := fun S => by
        apply Subtype.ext
        change G*(G⁻¹*S.val) = S.val
        rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv G hdet,Matrix.one_mul]
      map_add' := fun N P => by
        apply Subtype.ext
        exact Matrix.mul_add _ _ _
      map_smul' := fun c N => by
        apply Subtype.ext
        exact Matrix.mul_smul _ _ _ }

theorem kernel_finrank (hQ : Q.polarBilin.Nondegenerate) :
    Module.finrank K (LinearMap.ker (QuadraticOrthogonal.identityQuadraticDerivativeLinear b Q)) =
      r*(r-1)/2 :=
  (kernelAlternatingEquiv K r b Q hQ).finrank_eq.trans (alternating_finrank K r)
end LocalDensityMass.QuadraticTangentRank

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M K : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [Field K] [Algebra A K] {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

theorem identityCotangentDual_finrank
    (hQ : (ScalarExtension.quadratic (T := K) Q).polarBilin.Nondegenerate) :
    letI := identityPointAlgebra b Q K
    letI := identityPointTower b Q K
    Module.finrank K ((K ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[K] K) = r*(r-1)/2 := by
  letI := identityPointAlgebra b Q K
  letI := identityPointTower b Q K
  exact (identityCotangentDualKernelEquiv b Q).finrank_eq.trans
    (QuadraticTangentRank.kernel_finrank K r (b.baseChange K) _ hQ)

/-- Full quotient finite type supplies cotangent finiteness internally. -/
theorem identityCotangent_finrank
    (hQ : (ScalarExtension.quadratic (T := K) Q).polarBilin.Nondegenerate) :
    letI := identityPointAlgebra b Q K
    letI := identityPointTower b Q K
    Module.finrank K (K ⊗[Ring b Q] Ω[Ring b Q⁄A]) = r*(r-1)/2 := by
  classical
  letI := identityPointAlgebra b Q K
  letI := identityPointTower b Q K
  let V := K ⊗[Ring b Q] Ω[Ring b Q⁄A]
  letI : Algebra.FiniteType A (Ring b Q) := finiteType b Q
  letI : Module.Finite (Ring b Q) Ω[Ring b Q⁄A] := inferInstance
  letI : Module.Finite K V := inferInstance
  have hd : Module.finrank K (V →ₗ[K] K) = Module.finrank K V :=
    (Module.Basis.ofVectorSpace K V).toDualEquiv.symm.finrank_eq
  exact hd.symm.trans (identityCotangentDual_finrank b Q hQ)
end LocalDensityMass.QuadraticOrthogonal
