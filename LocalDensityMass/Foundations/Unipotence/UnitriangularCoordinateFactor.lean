import LocalDensityMass.Lattice.CoordinateBasisConjugation
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineUniversalCoordinateMatrix
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateClosedEmbedding
import LocalDensityMass.Foundations.Unipotence.UnitriangularCoordinates

/-! Whole universal coordinates factor through the unitriangular quotient.
Surjectivity is derived from counit recovery and inverse basis change. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.LoweringBasis
variable {K W T : Type u} [Field K] [AddCommGroup W] [Module K W]
  [CommRing T] [Algebra K T] {d N : ℕ}
  (a : Basis (Fin d) K W) (b : Basis (Fin N) K W)

/-- No coefficient leaves the scalar subalgebra during basis conjugation. -/
theorem conjugate_mem (S : Subalgebra K T) (M : Matrix (Fin d) (Fin d) T)
    (hM : ∀ i j, M i j ∈ S) : ∀ i j, conjugate a b T M i j ∈ S := by
  intro i j
  simp only [conjugate,Matrix.mul_apply]
  apply S.sum_mem
  intro r _
  apply S.mul_mem
  · apply S.sum_mem
    intro s _
    exact S.mul_mem (S.algebraMap_mem _) (hM s r)
  · exact S.algebraMap_mem _
end LocalDensityMass.LoweringBasis

namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
  (K : Type u) [Field K] [Algebra k K]
  {N : ℕ} (b : Basis (Fin N) K (K ⊗[k] carrier (k := k) R))

/-- Both universal inverse arrays after geometric change of ordered basis. -/
def geometricGLPoint : NaiveOrthogonal.Point (0 : Matrix (Fin N) (Fin N) K) (K ⊗[k] R) :=
  LoweringBasis.pointConjugate ((basis (k := k) R).baseChange K) b (K ⊗[k] R)
    { matrix := (geometricMatrix (k := k) R K)
      inverse := (matrixPoint (k := k) R R (𝟙 _)).inverse.map
        (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R)
      mul_inverse := by
        rw [geometricMatrix,← Matrix.map_mul,(matrixPoint (k := k) R R (𝟙 _)).mul_inverse]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      inverse_mul := by
        rw [geometricMatrix,← Matrix.map_mul,(matrixPoint (k := k) R R (𝟙 _)).inverse_mul]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      gram_eq := by simp }

/-- The universal scalar point identifies both geometric arrays. -/
theorem geometricGLPoint_entries
    (hall : ∀ i j : Fin N, j ≤ i →
      LoweringBasis.conjugate ((basis (k := k) R).baseChange K) b (K ⊗[k] R)
        (matrixPoint (k := k) R (K ⊗[k] R) (affineMap
          (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R))).matrix i j = (1 : Matrix (Fin N) (Fin N) (K ⊗[k] R)) i j ∧
      LoweringBasis.conjugate ((basis (k := k) R).baseChange K) b (K ⊗[k] R)
        (matrixPoint (k := k) R (K ⊗[k] R) (affineMap
          (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R))).inverse i j = (1 : Matrix (Fin N) (Fin N) (K ⊗[k] R)) i j) :
    Unitriangular.entries (geometricGLPoint (k := k) R K b).matrix ∧
      Unitriangular.entries (geometricGLPoint (k := k) R K b).inverse := by
  let φ : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  have hn := matrixPoint_natural (k := k) R R φ (𝟙 _)
  have he : pointsMap R φ (𝟙 _) = affineMap φ := by
    change affineMap φ ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [he] at hn
  have hboth (i j : Fin N) (hji : j ≤ i) := hall i j hji
  rw [hn] at hboth
  exact ⟨fun i j hji => (hboth i j hji).1,fun i j hji => (hboth i j hji).2⟩

variable (h : Unitriangular.entries (geometricGLPoint (k := k) R K b).matrix ∧
  Unitriangular.entries (geometricGLPoint (k := k) R K b).inverse)

/-- Genuine coordinate factor through the entire represented unitriangular ring. -/
def unitriangularCoordinates : Unitriangular.Ring K N →ₐ[K] K ⊗[k] R :=
  Unitriangular.lift ⟨geometricGLPoint (k := k) R K b,h⟩

/-- Both full GL coordinate arrays factor, before any test specialization. -/
theorem unitriangularCoordinates_comp :
    (unitriangularCoordinates (k := k) R K b h).comp (Unitriangular.quotient K N) =
      NaiveOrthogonal.lift 0 (geometricGLPoint (k := k) R K b) := rfl

/-- All old universal forward entries lie in the new coordinate range, by
reverse change of basis, not by a supplied surjectivity witness. -/
theorem oldMatrix_mem_unitriangular_range :
    ∀ i j, geometricMatrix (k := k) R K i j ∈ (unitriangularCoordinates (k := k) R K b h).range := by
  let S := (unitriangularCoordinates (k := k) R K b h).range
  have hnew (i j : Fin N) : (geometricGLPoint (k := k) R K b).matrix i j ∈ S := by
    exact ⟨Unitriangular.quotient K N (Unitriangular.coefficient K N (false,i,j)),
      NaiveOrthogonal.lift_forward _ _ i j⟩
  have hall := LoweringBasis.conjugate_mem b ((basis (k := k) R).baseChange K) S _ hnew
  simpa only [geometricGLPoint,LoweringBasis.pointConjugate,LoweringBasis.conjugate_reverse] using hall

/-- Counit recovery retains every finite-carrier value in the new range. -/
theorem carrier_mem_unitriangular_range (v : carrier (k := k) R) :
    (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R) v.val ∈
      (unitriangularCoordinates (k := k) R K b h).range := by
  let φ : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  let S := (unitriangularCoordinates (k := k) R K b h).range
  have hb (j : Fin (dimension (k := k) R)) : φ ((basis (k := k) R) j).val ∈ S := by
    rw [basis_value_recovery]
    simp only [map_sum,map_mul]
    apply S.sum_mem
    intro i _
    apply S.mul_mem (oldMatrix_mem_unitriangular_range (k := k) R K b h i j)
    rw [φ.commutes]
    rw [IsScalarTower.algebraMap_apply k K (K ⊗[k] R)]
    exact S.algebraMap_mem _
  have he := congrArg (fun x : carrier (k := k) R => φ x.val) ((basis (k := k) R).sum_repr v)
  change φ v.val ∈ S
  rw [← he]
  simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul]
  apply S.sum_mem
  intro j _
  simp only [Algebra.smul_def]
  apply S.mul_mem _ (hb j)
  rw [IsScalarTower.algebraMap_apply k K (K ⊗[k] R)]
  exact S.algebraMap_mem _

/-- Algebra generators and full tensor induction derive entire
coordinate surjectivity, including empty carriers and zero coefficient rings. -/
theorem unitriangularCoordinates_surjective :
    Function.Surjective (unitriangularCoordinates (k := k) R K b h) := by
  let S := (unitriangularCoordinates (k := k) R K b h).range
  let φ : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  have htop : (⊤ : Subalgebra k R) ≤ (S.restrictScalars k).comap φ := by
    rw [← AffineRegularPoints.generators_spec (k := k) R]
    apply Algebra.adjoin_le
    intro r hr
    exact carrier_mem_unitriangular_range (k := k) R K b h ⟨r,generator_mem (k := k) R r hr⟩
  have hright (r : R) : φ r ∈ S := htop (by trivial)
  have hall (z : K ⊗[k] R) : z ∈ S := by
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | add x y hx hy => exact S.add_mem hx hy
    | tmul a r =>
      simpa [φ,TensorProduct.smul_tmul'] using S.smul_mem (hright r) a
  exact fun z => hall z
/-- Genuine categorical factor to the represented unitriangular scheme. -/
def unitriangularMorphism : affine (A := K) (K ⊗[k] R) ⟶ Unitriangular.object K N :=
  affineMap (unitriangularCoordinates (k := k) R K b h)

/-- Counit recovery makes the factor a CLOSED immersion. -/
theorem unitriangularMorphism_closed : IsClosedImmersion (unitriangularMorphism (k := k) R K b h).left :=
  IsClosedImmersion.spec_of_surjective _ (unitriangularCoordinates_surjective (k := k) R K b h)

/-- Exact entire factor square with the same conjugated universal GL arrays. -/
theorem unitriangularMorphism_factor :
    unitriangularMorphism (k := k) R K b h ≫ Unitriangular.inclusion K N =
      affineMap (NaiveOrthogonal.lift 0 (geometricGLPoint (k := k) R K b)) := by
  exact Unitriangular.affineMap_lift_factor K N
    (T := K ⊗[k] R) ⟨geometricGLPoint (k := k) R K b,h⟩

end LocalDensityMass.AffineFiniteCoordinate
