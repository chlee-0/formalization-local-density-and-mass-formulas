import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSymmetricDegrees
import LocalDensityMass.Foundations.Representations.RepresentationProjectiveOrbit

/-! Pullbacks of represented linear actions on the scalar extension of the same
dual symmetric algebra. This is an algebraic action prerequisite, not a Proj action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct BigOperators Matrix CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  {T : Type u} [CommRing T] [Algebra k T]

/-- The dual pullback sends coordinate i to row i of the matrix. -/
def symmetricMatrixPullback (M : Matrix (Fin n) (Fin n) T) :
    T ⊗[k] SymmetricAlgebra k (Module.Dual k V) →ₐ[T]
      T ⊗[k] SymmetricAlgebra k (Module.Dual k V) :=
  AlgHom.liftEquiv k T _ _ (SymmetricAlgebra.lift
    (b.dualBasis.constr k (fun i => ∑ j, M i j ⊗ₜ[k] dualSymmetricCoordinate b j)))

@[simp] theorem symmetricMatrixPullback_coordinate
    (M : Matrix (Fin n) (Fin n) T) (a : T) (i : Fin n) :
    symmetricMatrixPullback b M (a ⊗ₜ[k] dualSymmetricCoordinate b i) =
      ∑ j, (a * M i j) ⊗ₜ[k] dualSymmetricCoordinate b j := by
  change a • SymmetricAlgebra.lift
    (b.dualBasis.constr k (fun i => ∑ j, M i j ⊗ₜ[k] dualSymmetricCoordinate b j))
      (SymmetricAlgebra.ι k _ (b.dualBasis i)) = _
  rw [SymmetricAlgebra.lift_ι_apply,Basis.constr_basis,Finset.smul_sum]
  simp only [TensorProduct.smul_tmul',smul_eq_mul]

@[simp] theorem symmetricMatrixPullback_scalar
    (M : Matrix (Fin n) (Fin n) T) (a : T) :
    symmetricMatrixPullback b M (a ⊗ₜ[k] 1) = a ⊗ₜ[k] 1 :=
  (symmetricMatrixPullback b M).commutes a

/-- Algebra maps on this tensor algebra are determined by its dual coordinates. -/
theorem symmetricScalarHom_ext
    {B : Type u} [CommRing B] [Algebra T B] [Algebra k B] [IsScalarTower k T B]
    {f g : T ⊗[k] SymmetricAlgebra k (Module.Dual k V) →ₐ[T] B}
    (h : ∀ i, f (1 ⊗ₜ[k] dualSymmetricCoordinate b i) =
      g (1 ⊗ₜ[k] dualSymmetricCoordinate b i)) : f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply SymmetricAlgebra.algHom_ext
  apply b.dualBasis.ext
  exact h

@[simp] theorem symmetricMatrixPullback_one :
    symmetricMatrixPullback b (1 : Matrix (Fin n) (Fin n) T) = AlgHom.id T _ := by
  classical
  apply symmetricScalarHom_ext b
  intro i
  simp [Matrix.one_apply,TensorProduct.ite_tmul]

/-- Pullback reverses composition: first M on vectors, then N on functions. -/
theorem symmetricMatrixPullback_mul (M N : Matrix (Fin n) (Fin n) T) :
    (symmetricMatrixPullback b N).comp (symmetricMatrixPullback b M) =
      symmetricMatrixPullback b (M * N) := by
  apply symmetricScalarHom_ext b
  intro i
  simp only [AlgHom.comp_apply,symmetricMatrixPullback_coordinate,one_mul,map_sum]
  simp only [Matrix.mul_apply,TensorProduct.sum_tmul]
  rw [Finset.sum_comm]

/-- Every matrix unit gives both inverse algebra maps on the scalar extension. -/
def symmetricMatrixEquiv (M : (Matrix (Fin n) (Fin n) T)ˣ) :
    T ⊗[k] SymmetricAlgebra k (Module.Dual k V) ≃ₐ[T]
      T ⊗[k] SymmetricAlgebra k (Module.Dual k V) :=
  AlgEquiv.ofAlgHom (symmetricMatrixPullback b (M : Matrix (Fin n) (Fin n) T))
    (symmetricMatrixPullback b (↑M⁻¹ : Matrix (Fin n) (Fin n) T))
    (by rw [symmetricMatrixPullback_mul,M.inv_mul,symmetricMatrixPullback_one])
    (by rw [symmetricMatrixPullback_mul,M.mul_inv,symmetricMatrixPullback_one])

@[simp] theorem symmetricMatrixEquiv_toAlgHom (M : (Matrix (Fin n) (Fin n) T)ˣ) :
    (symmetricMatrixEquiv b M).toAlgHom = symmetricMatrixPullback b M.val := rfl

/-- Evaluation of the entire scalar symmetric algebra at a receiving vector. -/
def scalarSymmetricEvaluation (v : Fin n → T) :
    T ⊗[k] SymmetricAlgebra k (Module.Dual k V) →ₐ[T] T :=
  AlgHom.liftEquiv k T _ _ (symmetricCoordinateEvaluation b v)

@[simp] theorem scalarSymmetricEvaluation_coordinate (v : Fin n → T) (a : T) (i : Fin n) :
    scalarSymmetricEvaluation b v (a ⊗ₜ[k] dualSymmetricCoordinate b i) = a * v i := by
  simp [scalarSymmetricEvaluation,smul_eq_mul,symmetricCoordinateEvaluation_coordinate]

/-- The whole pullback evaluates at the same matrix-transformed vector over every ring. -/
theorem symmetricMatrixPullback_evaluate (M : Matrix (Fin n) (Fin n) T) (v : Fin n → T) :
    (scalarSymmetricEvaluation b v).comp (symmetricMatrixPullback b M) =
      scalarSymmetricEvaluation b (M.mulVec v) := by
  apply symmetricScalarHom_ext b
  intro i
  simp [Matrix.mulVec,dotProduct]

/-- The receiving scalar map on the same tensor symmetric algebra. -/
def symmetricScalarMap {U : Type u} [CommRing U] [Algebra k U] (f : T →ₐ[k] U) :
    T ⊗[k] SymmetricAlgebra k (Module.Dual k V) →ₐ[k]
      U ⊗[k] SymmetricAlgebra k (Module.Dual k V) :=
  Algebra.TensorProduct.map f (AlgHom.id k _)

/-- Every receiving algebra map commutes with the entire matrix pullback. -/
theorem symmetricMatrixPullback_natural {U : Type u} [CommRing U] [Algebra k U]
    (f : T →ₐ[k] U) (M : Matrix (Fin n) (Fin n) T) :
    (symmetricScalarMap (V := V) f).comp ((symmetricMatrixPullback b M).restrictScalars k) =
      ((symmetricMatrixPullback b (M.map f)).restrictScalars k).comp
        (symmetricScalarMap (V := V) f) := by
  apply Algebra.TensorProduct.ext
  · ext a
    change symmetricScalarMap (V := V) f (symmetricMatrixPullback b M (a ⊗ₜ[k] 1)) =
      symmetricMatrixPullback b (M.map f) (symmetricScalarMap (V := V) f (a ⊗ₜ[k] 1))
    simp [symmetricScalarMap]
  · apply SymmetricAlgebra.algHom_ext
    apply b.dualBasis.ext
    intro i
    change symmetricScalarMap (V := V) f
      (symmetricMatrixPullback b M (1 ⊗ₜ[k] dualSymmetricCoordinate b i)) =
      symmetricMatrixPullback b (M.map f)
        (symmetricScalarMap (V := V) f (1 ⊗ₜ[k] dualSymmetricCoordinate b i))
    simp [symmetricScalarMap]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (r : SchemeLinear.Representation E b)

/-- Both maps come from the same represented matrix at an arbitrary scheme point. -/
def symmetricSchemeEquiv (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ E) :
    NaiveOrthogonal.globalRing X ⊗[k] SymmetricAlgebra k (Module.Dual k V) ≃ₐ[NaiveOrthogonal.globalRing X]
      NaiveOrthogonal.globalRing X ⊗[k] SymmetricAlgebra k (Module.Dual k V) :=
  symmetricMatrixEquiv b (RepresentationProjectiveOrbit.matrixUnits E b r X p)

/-- The group unit pulls every symmetric polynomial back identically. -/
theorem symmetricSchemeEquiv_one (X : Over (NaiveOrthogonal.Base (A := k))) :
    (symmetricSchemeEquiv b E r X 1).toAlgHom = AlgHom.id _ _ := by
  simp only [symmetricSchemeEquiv,symmetricMatrixEquiv_toAlgHom,map_one,
    Units.val_one,symmetricMatrixPullback_one]

/-- Multiplication gives the contravariant whole algebra action law. -/
theorem symmetricSchemeEquiv_mul (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E) :
    (symmetricSchemeEquiv b E r X (p*q)).toAlgHom =
      (symmetricSchemeEquiv b E r X q).toAlgHom.comp
        (symmetricSchemeEquiv b E r X p).toAlgHom := by
  simp only [symmetricSchemeEquiv,symmetricMatrixEquiv_toAlgHom,map_mul,Units.val_mul]
  exact (symmetricMatrixPullback_mul b _ _).symm

/-- Every vector and every numerator evaluate at the represented image. -/
theorem symmetricSchemeEquiv_evaluate (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ E) (v : Fin n → NaiveOrthogonal.globalRing X) :
    (scalarSymmetricEvaluation b v).comp (symmetricSchemeEquiv b E r X p).toAlgHom =
      scalarSymmetricEvaluation b ((RepresentationOrbit.arrays E b r X p).matrix.mulVec v) :=
  symmetricMatrixPullback_evaluate b _ v

/-- Whole action compatibility with every scheme map,including nonaffine tests. -/
theorem symmetricSchemeEquiv_natural {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (p : Y ⟶ E) :
    (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)).comp
        ((symmetricSchemeEquiv b E r Y p).toAlgHom.restrictScalars k) =
      ((symmetricSchemeEquiv b E r X (f ≫ p)).toAlgHom.restrictScalars k).comp
        (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)) := by
  change (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f)).comp
    ((symmetricMatrixPullback b (↑(RepresentationProjectiveOrbit.matrixUnits E b r Y p))).restrictScalars k) =
    ((symmetricMatrixPullback b (↑(RepresentationProjectiveOrbit.matrixUnits E b r X (f ≫ p)))).restrictScalars k).comp
      (symmetricScalarMap (V := V) (NaiveOrthogonal.globalPullback f))
  rw [RepresentationProjectiveOrbit.matrixUnits_precompose]
  exact symmetricMatrixPullback_natural b _ _

/-- Inverse pullback is an honest group action on the same scalar symmetric algebra.
The inverse is essential: direct function pullback reverses multiplication. -/
def symmetricSchemeAction (X : Over (NaiveOrthogonal.Base (A := k))) :
    (X ⟶ E) →* (NaiveOrthogonal.globalRing X ⊗[k]
      SymmetricAlgebra k (Module.Dual k V) ≃ₐ[NaiveOrthogonal.globalRing X]
        NaiveOrthogonal.globalRing X ⊗[k] SymmetricAlgebra k (Module.Dual k V)) where
  toFun p := symmetricSchemeEquiv b E r X p⁻¹
  map_one' := by
    rw [inv_one]
    apply AlgEquiv.coe_toAlgHom_injective
    exact (symmetricSchemeEquiv_one b E r X).trans (AlgHom.ext fun _ => rfl)
  map_mul' p q := by
    rw [mul_inv_rev]
    apply AlgEquiv.coe_toAlgHom_injective
    exact (symmetricSchemeEquiv_mul b E r X q⁻¹ p⁻¹).trans (AlgHom.ext fun _ => rfl)

/-- The action evaluates at the INVERSE represented vector. -/
theorem symmetricSchemeAction_evaluate (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ E) (v : Fin n → NaiveOrthogonal.globalRing X) :
    (scalarSymmetricEvaluation b v).comp (symmetricSchemeAction b E r X p).toAlgHom =
      scalarSymmetricEvaluation b ((RepresentationOrbit.arrays E b r X p⁻¹).matrix.mulVec v) :=
  symmetricSchemeEquiv_evaluate b E r X p⁻¹ v

end LocalDensityMass.RepresentationProjectiveCharts
