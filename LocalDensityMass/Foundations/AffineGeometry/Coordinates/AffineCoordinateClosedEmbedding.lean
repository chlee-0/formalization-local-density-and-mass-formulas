import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateMatrices

/-! Counit recovery makes the same finite coaction a closed GL embedding. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]

/-- Counit on each scalar basis vector has its coefficient value. -/
theorem counitEvaluate_basis (i : Fin (dimension (k := k) R)) :
    counitEvaluate (k := k) R R (((basis (k := k) R).baseChange R) i) =
      algebraMap k R (epsilon (k := k) R ((basis (k := k) R) i).val) := by
  simp [Basis.baseChange_apply,counitEvaluate,LinearMap.liftBaseChange_tmul]

/-- Every basis coordinate is an explicit finite sum of GL matrix coefficients. -/
theorem basis_value_recovery (j : Fin (dimension (k := k) R)) :
    ((basis (k := k) R) j).val =
      ∑ i, (matrixPoint (k := k) R R (𝟙 _)).matrix i j *
        algebraMap k R (epsilon (k := k) R ((basis (k := k) R) i).val) := by
  have h := ((basis (k := k) R).baseChange R).sum_repr
    (action (k := k) R R (𝟙 _) (1 ⊗ₜ[k] (basis (k := k) R) j))
  have hc := congrArg (counitEvaluate (k := k) R R) h
  rw [action_counit,AffineGroupCoalgebra.coordinates_id] at hc
  simp only [map_sum,map_smul,counitEvaluate_basis,smul_eq_mul,AlgHom.id_apply] at hc
  simpa only [matrixPoint,LinearMap.toMatrix_apply,Basis.baseChange_apply] using hc.symm

/-- Counit recovery puts ALL finite-carrier values in the coordinate-map range. -/
theorem carrier_value_mem_range (v : carrier (k := k) R) :
    v.val ∈ (glCoordinates (k := k) R).range := by
  have hb (j : Fin (dimension (k := k) R)) :
      ((basis (k := k) R) j).val ∈ (glCoordinates (k := k) R).range := by
    rw [basis_value_recovery]
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.mul_mem
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false,i,j)),NaiveOrthogonal.lift_forward _ _ i j⟩
    · exact Subalgebra.algebraMap_mem _ _
  have hv := congrArg (carrier (k := k) R).subtype ((basis (k := k) R).sum_repr v)
  change (carrier (k := k) R).subtype v ∈ _
  rw [← hv]
  simp only [map_sum,map_smul]
  apply Subalgebra.sum_mem
  intro j _
  exact Subalgebra.smul_mem _ (hb j) _

/-- Algebra generators are recovered, so the entire coordinate map is surjective. -/
theorem glCoordinates_surjective : Function.Surjective (glCoordinates (k := k) R) := by
  have htop : (glCoordinates (k := k) R).range = ⊤ := by
    apply top_unique
    rw [← AffineRegularPoints.generators_spec (k := k) R]
    apply Algebra.adjoin_le
    intro r hr
    exact carrier_value_mem_range (k := k) R ⟨r,generator_mem (k := k) R r hr⟩
  intro r
  have hr : r ∈ (glCoordinates (k := k) R).range := by rw [htop]; trivial
  exact hr

/-- The represented general linear scheme; both inverse matrices are retained. -/
abbrev glObject : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (NaiveOrthogonal.projection
  (0 : Matrix (Fin (dimension (k := k) R)) (Fin (dimension (k := k) R)) k))

local instance glGroup : GrpObj (glObject (k := k) R) := NaiveOrthogonal.groupObject _

/-- Morphism of schemes over k, constructed from same universal coaction. -/
def glMorphism : affine (A := k) R ⟶ glObject (k := k) R :=
  affineMap (glCoordinates (k := k) R)

/-- The coordinate morphism is a closed immersion. -/
theorem glMorphism_closed : IsClosedImmersion (glMorphism (k := k) R).left :=
  IsClosedImmersion.spec_of_surjective _ (glCoordinates_surjective (k := k) R)
end LocalDensityMass.AffineFiniteCoordinate
