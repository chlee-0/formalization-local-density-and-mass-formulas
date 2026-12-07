import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme
import LocalDensityMass.Geometry.Smoothening.OrthogonalTangent

/-! For the residual dimension calculation, use square-zero identity points of the full
quadratic coordinate algebra. Diagonal quadratic conditions, both inverse
matrices and the entire identity counit are retained in all characteristics. -/
noncomputable section
open Matrix Module TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section Expansion
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q : QuadraticForm B V)

/-- A quadratic polynomial vanishes on vectors whose finite basis
coordinates lie in a square-zero ideal. No invertibility of two is used. -/
theorem quadratic_eq_zero_of_squareZero (I : Ideal B) (hI : I ^ 2 = ⊥)
    (y : V) (hy : ∀ j, b.repr y j ∈ I) : Q y = 0 := by
  letI := Module.Free.of_basis b
  let p := ScalarExtension.representative Q
  have hq : Q y = p y y := by
    exact (congrArg (fun q : QuadraticForm B V => q y)
      (ScalarExtension.representative_spec Q)).symm
  have hz (i j : Fin r) : (b.repr y i) * (b.repr y j) = 0 := by
    have h := Ideal.mul_mem_mul (hy i) (hy j)
    simpa [← pow_two, hI] using h
  rw [hq]
  calc
    p y y = p (∑ i, b.repr y i • b i) (∑ j, b.repr y j • b j) := by
      rw [b.sum_repr y]
    _ = ∑ j, ∑ i, ((b.repr y j) * (b.repr y i)) * p (b i) (b j) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = 0 := by simp only [hz, zero_mul, Finset.sum_const_zero]

/-- The perturbation has every basis coordinate in I. -/
theorem identityPerturbation_mem (I : Ideal B) (N : Matrix (Fin r) (Fin r) B)
    (hN : ∀ i j, N i j ∈ I) (x : V) (i : Fin r) :
    b.repr (Matrix.toLin b b N x) i ∈ I := by
  rw [Matrix.repr_toLin]
  change (N *ᵥ b.repr x) i ∈ I
  change ∑ j, N i j * b.repr x j ∈ I
  exact I.sum_mem fun j _ => I.mul_mem_right _ (hN i j)

/-- The full quadratic identity expansion has its polar derivative, with
no Gram surrogate and no discarded diagonal equations. -/
theorem squareZero_identity_quadratic (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : Matrix (Fin r) (Fin r) B) (hN : ∀ i j, N i j ∈ I) (x : V) :
    Q (Matrix.toLin b b (1 + N) x) = Q x + Q.polarBilin x (Matrix.toLin b b N x) := by
  have hx : Matrix.toLin b b (1 + N) x = x + Matrix.toLin b b N x := by
    rw [map_add, LinearMap.add_apply, Matrix.toLin_one, LinearMap.id_apply]
  have hz := quadratic_eq_zero_of_squareZero b Q I hI (Matrix.toLin b b N x)
    (identityPerturbation_mem b I N hN x)
  rw [hx, QuadraticMap.map_add Q, hz, add_zero]
  rfl

/-- The derivative is B-linear in the perturbation matrix, including its
values on every vector, not only on distinct pairs of basis vectors. -/
def identityQuadraticDerivativeLinear : Matrix (Fin r) (Fin r) B →ₗ[B] (V → B) where
  toFun N x := Q.polarBilin x (Matrix.toLin b b N x)
  map_add' N P := by
    funext x
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' c N := by
    funext x
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem squareZero_identity_quadratic_iff (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : Matrix (Fin r) (Fin r) B) (hN : ∀ i j, N i j ∈ I) :
    (∀ x, Q (Matrix.toLin b b (1 + N) x) = Q x) ↔
      ∀ x, Q.polarBilin x (Matrix.toLin b b N x) = 0 := by
  simp only [squareZero_identity_quadratic b Q I hI N hN, add_eq_left]
end Expansion

variable {A M B : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [CommRing B] [Algebra A B] {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- Ideal-valued quadratic identity perturbations on the same tensor module. -/
def SquareZeroIdentityTangent (I : Ideal B) :=
  {N : Matrix (Fin r) (Fin r) B // (∀ i j, N i j ∈ I) ∧
    ∀ x : B ⊗[A] M, (ScalarExtension.quadratic (T := B) Q).polarBilin x
      (Matrix.toLin (b.baseChange B) (b.baseChange B) N x) = 0}

/-- Both inverse matrices come from the square-zero linear-group comparison. -/
def squareZeroIdentityPoint (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : SquareZeroIdentityTangent b Q I) : pointGroup b Q B := by
  let z : NaiveOrthogonal.SquareZeroIdentityTangent (0 : Matrix (Fin r) (Fin r) A) I :=
    ⟨N.val, N.property.1, by simp [NaiveOrthogonal.identityGramDerivative]⟩
  refine ⟨NaiveOrthogonal.squareZeroIdentityPoint 0 I hI z, ?_⟩
  change ∀ x, ScalarExtension.quadratic Q
    (Matrix.toLin (b.baseChange B) (b.baseChange B) (1 + N.val) x) = _
  exact (squareZero_identity_quadratic_iff (b.baseChange B) (ScalarExtension.quadratic Q)
    I hI N.val N.property.1).mpr N.property.2

@[simp] theorem squareZeroIdentityPoint_matrix (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : SquareZeroIdentityTangent b Q I) :
    (squareZeroIdentityPoint b Q I hI N).val.matrix = 1 + N.val := rfl

@[simp] theorem squareZeroIdentityPoint_inverse (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : SquareZeroIdentityTangent b Q I) :
    (squareZeroIdentityPoint b Q I hI N).val.inverse = 1 - N.val := rfl

/-- Identity reduction is on the literal full forward coordinates; inverse coordinates are retained. -/
def IdentityReductionPoint (I : Ideal B) :=
  {g : pointGroup b Q B // g.val.matrix.map (Ideal.Quotient.mk I) = 1}

@[simp] theorem squareZeroIdentityPoint_reduction (I : Ideal B) (hI : I ^ 2 = ⊥)
    (N : SquareZeroIdentityTangent b Q I) :
    (squareZeroIdentityPoint b Q I hI N).val.matrix.map (Ideal.Quotient.mk I) = 1 := by
  exact NaiveOrthogonal.squareZeroIdentityPoint_reduction 0 I hI
    ⟨N.val, N.property.1, by simp [NaiveOrthogonal.identityGramDerivative]⟩

/-- Recover the quadratic derivative condition from a full point over identity. -/
def squareZeroIdentityVector (I : Ideal B) (hI : I ^ 2 = ⊥)
    (g : IdentityReductionPoint b Q I) : SquareZeroIdentityTangent b Q I := by
  let z : NaiveOrthogonal.IdentityReductionPoint (0 : Matrix (Fin r) (Fin r) A) I :=
    ⟨g.val.val, g.property⟩
  let v := NaiveOrthogonal.squareZeroIdentityVector 0 I hI z
  refine ⟨v.val, v.property.1, ?_⟩
  have hm : 1 + v.val = g.val.val.matrix := by
    change 1 + (g.val.val.matrix - 1) = g.val.val.matrix
    abel
  apply (squareZero_identity_quadratic_iff (b.baseChange B) (ScalarExtension.quadratic Q)
    I hI v.val v.property.1).mp
  intro x
  rw [hm]
  exact g.val.property x

/-- All full quadratic points over identity equal the ideal-valued
quadratic tangent vectors, including both inverse coordinate arrays. -/
def squareZeroIdentityEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    SquareZeroIdentityTangent b Q I ≃ IdentityReductionPoint b Q I where
  toFun N := ⟨squareZeroIdentityPoint b Q I hI N, squareZeroIdentityPoint_reduction b Q I hI N⟩
  invFun := squareZeroIdentityVector b Q I hI
  left_inv N := by
    apply Subtype.ext
    change 1 + N.val - 1 = N.val
    abel
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : NaiveOrthogonal.IdentityReductionPoint
        (0 : Matrix (Fin r) (Fin r) A) I => z.val) ((NaiveOrthogonal.squareZeroIdentityEquiv
      (0 : Matrix (Fin r) (Fin r) A) I hI).apply_symm_apply ⟨g.val.val, g.property⟩)

/-- The quotient algebra represents exactly this full identity fibre. -/
def squareZeroIdentityCoordinateEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    SquareZeroIdentityTangent b Q I ≃
      {f : Ring b Q →ₐ[A] B // (represented b Q f).val.matrix.map (Ideal.Quotient.mk I) = 1} :=
  (squareZeroIdentityEquiv b Q I hI).trans
    { toFun := fun g => ⟨(represented b Q).symm g.val, by
        simpa only [Equiv.apply_symm_apply] using g.property⟩
      invFun := fun f => ⟨represented b Q f.val, f.property⟩
      left_inv := fun g => by apply Subtype.ext; exact (represented b Q).apply_symm_apply g.val
      right_inv := fun f => by apply Subtype.ext; exact (represented b Q).symm_apply_apply f.val }

/-- The full represented identity counit, on the same coordinate ring. -/
def identityCoordinateMap : Ring b Q →ₐ[A] B := (represented b Q).symm 1

theorem identityCoordinateMap_natural {C : Type u} [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C) : φ.comp (identityCoordinateMap b Q) = identityCoordinateMap b Q := by
  apply (represented b Q).injective
  rw [represented_natural]
  change pointMap b Q φ ((represented b Q) ((represented b Q).symm 1)) = _
  rw [Equiv.apply_symm_apply, map_one, identityCoordinateMap, Equiv.apply_symm_apply]

/-- No square-zero assumption is needed: forward reduction determines the
entire quotient AlgHom equality with its identity counit. -/
theorem identityReduction_iff_counit (I : Ideal B) (f : Ring b Q →ₐ[A] B) :
    (represented b Q f).val.matrix.map (Ideal.Quotient.mk I) = 1 ↔
      (Ideal.Quotient.mkₐ A I).comp f =
        (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap b Q) := by
  have hu : represented b Q ((Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap b Q)) = 1 := by
    rw [identityCoordinateMap_natural]
    exact (represented b Q).apply_symm_apply 1
  constructor
  · intro h
    apply (represented b Q).injective
    rw [hu, represented_natural]
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext
    · exact h
    · have hi := ((pointMap b Q (Ideal.Quotient.mkₐ A I)) (represented b Q f)).val.inverse_mul
      change ((pointMap b Q (Ideal.Quotient.mkₐ A I)) (represented b Q f)).val.matrix = 1 at h
      rw [h, Matrix.mul_one] at hi
      exact hi
  · intro h
    have he := congrArg (represented b Q) h
    rw [hu, represented_natural] at he
    exact congrArg (fun g : pointGroup b Q (B ⧸ I) => g.val.matrix) he
/-- The same full algebra, with its entire identity counit equation. -/
def squareZeroIdentityCounitEquiv (I : Ideal B) (hI : I ^ 2 = ⊥) :
    SquareZeroIdentityTangent b Q I ≃
      {f : Ring b Q →ₐ[A] B // (Ideal.Quotient.mkₐ A I).comp f =
        (Ideal.Quotient.mkₐ A I).comp (identityCoordinateMap b Q)} :=
  (squareZeroIdentityCoordinateEquiv b Q I hI).trans
    { toFun := fun f => ⟨f.val, (identityReduction_iff_counit b Q I f.val).mp f.property⟩
      invFun := fun f => ⟨f.val, (identityReduction_iff_counit b Q I f.val).mpr f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end LocalDensityMass.QuadraticOrthogonal
