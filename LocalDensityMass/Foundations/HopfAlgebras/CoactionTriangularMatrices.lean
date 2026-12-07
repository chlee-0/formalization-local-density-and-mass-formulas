import LocalDensityMass.Lattice.CoactionAdaptedBasis
import LocalDensityMass.Foundations.HopfAlgebras.CoactionCoefficientEvaluation
import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic
import LocalDensityMass.Foundations.Unipotence.GeometricUnitriangularGroupFactor

/-! Entire base-field coaction equations give simultaneous matrices over
all receiving algebras, before any density or geometric-point argument. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LoweringBasis
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {d N : ℕ} (a : Basis (Fin d) k V) (b : Basis (Fin N) k V)
  (T : Type u) [CommRing T] [Algebra k T]

/-- Scalar extension of the complete change-of-basis matrix. -/
theorem baseChange_identity_matrix :
    (LinearMap.toMatrix a b LinearMap.id).map (algebraMap k T) =
      LinearMap.toMatrix (a.baseChange T) (b.baseChange T) LinearMap.id := by
  ext i j
  simp only [Matrix.map_apply,LinearMap.toMatrix_apply,LinearMap.id_apply,
    Basis.baseChange_apply,Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

/-- Conjugation over every algebra is the same operator in the extended basis. -/
theorem conjugate_scalar_matrix (f : Module.End T (T ⊗[k] V)) :
    conjugate a b T (LinearMap.toMatrix (a.baseChange T) (a.baseChange T) f) =
      LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f := by
  rw [conjugate,baseChange_identity_matrix,baseChange_identity_matrix,
    ← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  rfl

/-- Explicit self-tensor basis cancellation retains every change-of-basis entry. -/
theorem conjugate_self_tensor (M : Matrix (Fin d) (Fin d) T) :
    conjugate (a.baseChange k) (b.baseChange k) T M = conjugate a b T M := by
  have hab := baseChange_identity_matrix a b k
  have hba := baseChange_identity_matrix b a k
  simp only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] at hab hba
  simp only [conjugate,← hab,← hba]
end LocalDensityMass.LoweringBasis



namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
  {N : ℕ} (b : Basis (Fin N) k (carrier (k := k) R))
  (hb : ∀ j : Fin N, TensorProduct.map
    (Submodule.span k {x | ∃ i : Fin N, i.val < j.val ∧ b i = x}).mkQ LinearMap.id
    (CoactionInvariants.defect (coaction (k := k) R) (b j)) = 0)

include hb

/-- Whole coaction entries specialize to identity entries in the
extended-basis operator for every receiving algebra, including zero. -/
theorem coaction_action_entries (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) (i j : Fin N) (hji : j ≤ i) :
    LinearMap.toMatrix (b.baseChange T) (b.baseChange T) (action (k := k) R T p) i j =
      (1 : Matrix (Fin N) (Fin N) T) i j := by
  classical
  simp only [LinearMap.toMatrix_apply,Basis.baseChange_apply,action_tmul,one_smul]
  change (b.baseChange T).repr
    ((TensorProduct.comm k (carrier (k := k) R) T)
      (TensorProduct.map LinearMap.id (coordinates R p).toLinearMap (coaction (k := k) R (b j)))) i = _
  rw [CoactionInvariants.evaluated_coefficient,
    CoactionInvariants.coefficient_entries (coaction (k := k) R) b hb i j hji]
  simp [Matrix.one_apply]

/-- Both old inverse arrays become unitriangular in same base-field basis. -/
theorem coaction_point_entries (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    Unitriangular.entries (LoweringBasis.conjugate (basis (k := k) R) b T
      (matrixPoint (k := k) R T p).matrix) ∧
    Unitriangular.entries (LoweringBasis.conjugate (basis (k := k) R) b T
      (matrixPoint (k := k) R T p).inverse) := by
  constructor
  · intro i j hji
    rw [matrixPoint,LoweringBasis.conjugate_scalar_matrix]
    exact coaction_action_entries (k := k) R b hb T p i j hji
  · intro i j hji
    rw [matrixPoint,LoweringBasis.conjugate_scalar_matrix]
    exact coaction_action_entries (k := k) R b hb T p⁻¹ i j hji

/-- The prior universal factor API works over k itself. The self-tensor basis is identified explicitly. No geometric field is required. -/
theorem coaction_self_tensor_entries :
    Unitriangular.entries (geometricGLPoint (k := k) R k (b.baseChange k)).matrix ∧
    Unitriangular.entries (geometricGLPoint (k := k) R k (b.baseChange k)).inverse := by
  apply geometricGLPoint_entries (k := k) R k (b.baseChange k)
  intro i j hji
  simp only [LoweringBasis.conjugate_self_tensor]
  have h := coaction_point_entries (k := k) R b hb (k ⊗[k] R)
    (affineMap (Algebra.TensorProduct.includeRight : R →ₐ[k] k ⊗[k] R))
  exact ⟨h.1 i j hji,h.2 i j hji⟩
end LocalDensityMass.AffineFiniteCoordinate
