import LocalDensityMass.Foundations.Smoothness.EtaleInitialCoefficients
import LocalDensityMass.Foundations.FlatDescent.StageTensorForms
import LocalDensityMass.Foundations.FlatDescent.StableTensor
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Finite-etale isometry coefficients in every same source A-stage. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]

private def choEtaleStageTensor (m : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (h : ∀ j,L.etaleIsometryInitialEnd D O p j ∈ L.smoothStage m) :
    O ⊗[A] L.smoothStage m :=
  ∑ j,D.finiteEtaleBasis O j ⊗ₜ[A]
    (⟨L.etaleIsometryInitialEnd D O p j,h j⟩ : L.smoothStage m)

private theorem choEtaleStageTensor_matrix (m : ℕ) (p : NaiveOrthogonal.Point L.gram O)
    (h : ∀ j,L.etaleIsometryInitialEnd D O p j ∈ L.smoothStage m) :
    L.smoothStageTensorMatrix O m (choEtaleStageTensor L D O m p h)=p.matrix-1 := by
  rw [choEtaleStageTensor,map_sum]
  simp only [L.smoothStageTensorMatrix_tmul]
  change (∑ j,D.finiteEtaleBasis O j •
    (etaleMatrixCoefficient (n:=n) D O j (p.matrix-1)).map (algebraMap A O))=_
  exact etaleMatrixCoefficient_sum D O _

private theorem choEtaleStageTensor_adjoint_matrix (m : ℕ)
    (p : NaiveOrthogonal.Point L.gram O)
    (h : ∀ j,L.etaleIsometryInitialEnd D O p j ∈ L.smoothStage m) :
    L.smoothStageTensorMatrix O m
      (L.smoothStageTensorAdjoint O m (choEtaleStageTensor L D O m p h))=p.inverse-1 := by
  rw [choEtaleStageTensor,map_sum,map_sum]
  simp only [L.smoothStageTensorAdjoint_tmul,L.smoothStageTensorMatrix_tmul]
  change (∑ j,D.finiteEtaleBasis O j •
    (L.initialAdjoint (L.etaleIsometryInitialEnd D O p j)).val.map
      (algebraMap A O))=_
  simp_rw [L.etaleIsometryInitialEnd_adjoint D O]
  have he := congrArg Matrix.transpose
    (etaleMatrixCoefficient_sum (n:=n) D O (p.inverse.transpose-1))
  simpa only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_map,
    Matrix.transpose_sub,Matrix.transpose_transpose,Matrix.transpose_one] using he

/-- Both equations force every coefficient through every A-stage. -/
theorem etaleIsometryCoefficient_stage (p : NaiveOrthogonal.Point L.gram O)
    (m : ℕ) (j : _) : L.etaleIsometryInitialEnd D O p j ∈ L.smoothStage m := by
  classical
  have hall : ∀ m,∀ k,L.etaleIsometryInitialEnd D O p k ∈ L.smoothStage m := by
    intro m
    induction m with
    | zero => intro k;rw [L.smoothStage_zero];exact NonUnitalAlgebra.mem_top
    | succ m hprev =>
        let X := choEtaleStageTensor L D O m p hprev
        have hx : L.smoothStageTensorMatrix O m X=p.matrix-1 :=
          choEtaleStageTensor_matrix L D O m p hprev
        have ha : L.smoothStageTensorMatrix O m (L.smoothStageTensorAdjoint O m X)=
            p.inverse-1 := choEtaleStageTensor_adjoint_matrix L D O m p hprev
        have hzero : L.smoothStageTensorPhiBar O m X=0 := by
          apply L.smoothStageTensorPhiBar_zero_of_isometry O m X
          rw [hx,show (1:Matrix (Fin n) (Fin n) O)+(p.matrix-1)=p.matrix from by abel]
          exact p.gram_eq
        have hazero : L.smoothStageTensorPhiBar O m (L.smoothStageTensorAdjoint O m X)=0 := by
          apply L.smoothStageTensorPhiBar_zero_of_isometry O m _
          rw [ha,show (1:Matrix (Fin n) (Fin n) O)+(p.inverse-1)=p.inverse from by abel]
          exact (NaiveOrthogonal.Point.inv L.gram p).gram_eq
        intro k
        exact ((L.smoothStageTensor_successor_coefficients D O m
          (fun k => ⟨L.etaleIsometryInitialEnd D O p k,hprev k⟩)).mp
          ⟨hzero,hazero⟩) k
  exact hall m j
/-- Stable preimage uses the internally proved coefficient induction and index. -/
def etaleStableTensor (p : NaiveOrthogonal.Point L.gram O) :
    O ⊗[A] L.stableEnd D :=
  choEtaleStageTensor L D O (L.stabilizationIndex D) p
    (fun j => L.etaleIsometryCoefficient_stage D O p _ j)

/-- The full isometry array,minus the identity,is recovered exactly. -/
theorem etaleStableTensor_matrix (p : NaiveOrthogonal.Point L.gram O) :
    L.stableTensorMatrix D O (L.etaleStableTensor D O p)=p.matrix-1 := by
  change L.smoothStageTensorMatrix O (L.stabilizationIndex D)
    (choEtaleStageTensor L D O (L.stabilizationIndex D) p
      (fun j => L.etaleIsometryCoefficient_stage D O p _ j))=p.matrix-1
  exact choEtaleStageTensor_matrix L D O _ p _

/-- The same construction also recovers the entire stored inverse array. -/
theorem etaleStableTensor_inverse_matrix (p : NaiveOrthogonal.Point L.gram O) :
    L.stableTensorMatrix D O
      (L.etaleStableTensor D O (NaiveOrthogonal.Point.inv L.gram p))=p.inverse-1 :=
  L.etaleStableTensor_matrix D O (NaiveOrthogonal.Point.inv L.gram p)
end LocalDensityMass.BasedLattice
