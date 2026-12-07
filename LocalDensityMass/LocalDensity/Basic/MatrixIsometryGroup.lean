import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! The isometry group of a Gram matrix over a compact coefficient ring.

For a Gram matrix `G` over a commutative topological ring `R`, the invertible matrices `u`
with `uᵀ G u = G` form a closed subgroup of the units of the matrix ring. When `R` is compact
Hausdorff and second countable, this group is a compact second-countable topological group,
so every finite left-invariant Borel measure on it is a constant multiple of a Haar measure.
For the valuation ring `A` of a nonarchimedean field (`x ∈ A ↔ ‖x‖ ≤ 1`, proper `K`), the
ring is compact, and each element gives an integral isometry of the mapped Gram with integral
inverse. These are the hypotheses of the checked translation lemmas. -/

noncomputable section

open Set Topology MeasureTheory

namespace LocalDensity.Common

section Group

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The isometry group of `G`: units `u` of the matrix ring with `uᵀ G u = G`. -/
def matrixIsometryGroup (G : Matrix (Fin n) (Fin n) R) :
    Subgroup (Matrix (Fin n) (Fin n) R)ˣ where
  carrier := {u | (u : Matrix (Fin n) (Fin n) R).transpose * G * u = G}
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) R).transpose * G * 1 = G
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' := by
    intro u v hu hv
    change ((u * v : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose * G *
      ((u * v : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = G
    change (u : Matrix (Fin n) (Fin n) R).transpose * G * u = G at hu
    change (v : Matrix (Fin n) (Fin n) R).transpose * G * v = G at hv
    rw [Units.val_mul]
    calc ((u : Matrix (Fin n) (Fin n) R) * v).transpose * G * ((u : Matrix (Fin n) (Fin n) R) * v)
        = (v : Matrix (Fin n) (Fin n) R).transpose *
            ((u : Matrix (Fin n) (Fin n) R).transpose * G * u) * v := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [hu, hv]
  inv_mem' := by
    intro u hu
    change (u : Matrix (Fin n) (Fin n) R).transpose * G * u = G at hu
    change ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose * G *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = G
    calc ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose * G *
          ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
        = ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose *
            ((u : Matrix (Fin n) (Fin n) R).transpose * G * u) *
            ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) := by rw [hu]
      _ = ((u : Matrix (Fin n) (Fin n) R) *
              ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)).transpose * G *
            ((u : Matrix (Fin n) (Fin n) R) *
              ((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem mem_matrixIsometryGroup (G : Matrix (Fin n) (Fin n) R) (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    u ∈ matrixIsometryGroup G ↔ (u : Matrix (Fin n) (Fin n) R).transpose * G * u = G :=
  Iff.rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The isometry group is closed in the units of the matrix ring. -/
theorem isClosed_matrixIsometryGroup [T2Space R] (G : Matrix (Fin n) (Fin n) R) :
    IsClosed (matrixIsometryGroup G : Set (Matrix (Fin n) (Fin n) R)ˣ) := by
  have hc : Continuous fun u : (Matrix (Fin n) (Fin n) R)ˣ =>
      (u : Matrix (Fin n) (Fin n) R).transpose * G * u :=
    (Units.continuous_val.matrix_transpose.matrix_mul continuous_const).matrix_mul
      Units.continuous_val
  exact isClosed_eq hc continuous_const

/-- Over a compact Hausdorff ring the isometry group is compact. -/
instance compactSpace_matrixIsometryGroup [T2Space R] [CompactSpace R]
    (G : Matrix (Fin n) (Fin n) R) : CompactSpace (matrixIsometryGroup G) := by
  haveI : CompactSpace (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → R))
  exact isCompact_iff_compactSpace.mp (isClosed_matrixIsometryGroup G).isCompact

/-- Over a compact Hausdorff second-countable ring the units of the matrix ring, and hence
the isometry group, are second countable. -/
theorem secondCountableTopology_units_matrix [T2Space R] [CompactSpace R]
    [SecondCountableTopology R] :
    SecondCountableTopology (Matrix (Fin n) (Fin n) R)ˣ := by
  haveI : CompactSpace (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → R))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → R))
  exact (Units.continuous_val.isClosedEmbedding fun _ _ h => Units.ext h).isEmbedding.secondCountableTopology

/-- **Haar uniqueness on the isometry group.** Every finite left-invariant measure on the
isometry group of `G` over a compact Hausdorff second-countable ring is a constant multiple of
any Haar measure. -/
theorem matrixIsometryGroup_measure_eq_smul [T2Space R] [CompactSpace R]
    [SecondCountableTopology R] (G : Matrix (Fin n) (Fin n) R)
    [MeasurableSpace (matrixIsometryGroup G)] [BorelSpace (matrixIsometryGroup G)]
    (μ' μ : Measure (matrixIsometryGroup G)) [μ.IsHaarMeasure] [IsFiniteMeasure μ']
    [μ'.IsMulLeftInvariant] :
    μ' = μ'.haarScalarFactor μ • μ := by
  haveI := secondCountableTopology_units_matrix (R := R) (n := n)
  haveI : SecondCountableTopology (matrixIsometryGroup G) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Measure.isMulLeftInvariant_eq_smul μ' μ

end Group

section Valuation

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

/-- The closed unit ball subring of a proper normed field is compact. -/
theorem compactSpace_subring_of_ball [ProperSpace K] (A : Subring K)
    (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) : CompactSpace A := by
  have hA : (A : Set K) = Metric.closedBall 0 1 := by
    ext x
    simp [hball]
  exact isCompact_iff_compactSpace.mp (hA ▸ isCompact_closedBall (0 : K) 1)

/-- An element of the isometry group of an integral Gram `G` gives, after inclusion into `K`,
an integral isometry of the mapped Gram whose inverse is also integral. -/
theorem matrixIsometryGroup_map_subtype (A : Subring K) (G : Matrix (Fin n) (Fin n) A)
    (u : matrixIsometryGroup G) :
    let g := A.subtype.mapMatrix ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
    let h := A.subtype.mapMatrix
      (((u⁻¹ : matrixIsometryGroup G) : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
    let GK := A.subtype.mapMatrix G
    g.transpose * GK * g = GK ∧ g * h = 1 ∧ h * g = 1 ∧
      (∀ a b, g a b ∈ A) ∧ ∀ a b, h a b ∈ A := by
  intro g h GK
  let U : Matrix (Fin n) (Fin n) A := ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  let V : Matrix (Fin n) (Fin n) A :=
    (((u⁻¹ : matrixIsometryGroup G) : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  have hu : U.transpose * G * U = G := u.property
  have hUV : U * V = 1 := by
    change ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
      (((u : (Matrix (Fin n) (Fin n) A)ˣ)⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) :
        Matrix (Fin n) (Fin n) A) = 1
    exact Units.mul_inv _
  have hVU : V * U = 1 := by
    change (((u : (Matrix (Fin n) (Fin n) A)ˣ)⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) :
        Matrix (Fin n) (Fin n) A) * ((u : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
      = 1
    exact Units.inv_mul _
  have htr : g.transpose = A.subtype.mapMatrix U.transpose := by
    ext a b
    rfl
  refine ⟨?_, ?_, ?_, fun a b => (U a b).property, fun a b => (V a b).property⟩
  · rw [htr]
    change A.subtype.mapMatrix U.transpose * A.subtype.mapMatrix G * A.subtype.mapMatrix U =
      A.subtype.mapMatrix G
    rw [← map_mul, ← map_mul, hu]
  · change A.subtype.mapMatrix U * A.subtype.mapMatrix V = 1
    rw [← map_mul, hUV, map_one]
  · change A.subtype.mapMatrix V * A.subtype.mapMatrix U = 1
    rw [← map_mul, hVU, map_one]

end Valuation

end LocalDensity.Common
