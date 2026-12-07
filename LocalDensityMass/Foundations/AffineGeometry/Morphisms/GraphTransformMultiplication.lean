import LocalDensityMass.Foundations.Representations.RepresentationOrbit
import LocalDensityMass.Lattice.SubspaceGraphInputBasis

/-! Exact operator composition for finite scheme representations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.RepresentationOrbit
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b)
attribute [local instance] orbitTargetGroup

/-- The old inverse-matrix representation composes in the opposite group order. -/
theorem linearOperator_ordered_mul
    (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ E) (d : Bool) :
    Matrix.toLin (b.baseChange (NaiveOrthogonal.globalRing X))
      (b.baseChange (NaiveOrthogonal.globalRing X))
      (if d then (arrays E b r X (if d then h*g else g*h)).inverse
        else (arrays E b r X (if d then h*g else g*h)).matrix) =
    (Matrix.toLin (b.baseChange (NaiveOrthogonal.globalRing X))
      (b.baseChange (NaiveOrthogonal.globalRing X))
      (if d then (arrays E b r X g).inverse else (arrays E b r X g).matrix)).comp
    (Matrix.toLin (b.baseChange (NaiveOrthogonal.globalRing X))
      (b.baseChange (NaiveOrthogonal.globalRing X))
      (if d then (arrays E b r X h).inverse else (arrays E b r X h).matrix)) := by
  have hp (a b' : X ⟶ E) : arrays E b r X (a*b') = arrays E b r X a * arrays E b r X b' := by
    dsimp [arrays]
    rw [MonObj.mul_comp,map_mul]
  cases d
  · simp only [Bool.false_eq_true,ite_false,hp]
    rw [← Matrix.toLin_mul]
    rfl
  · simp only [ite_true,hp]
    rw [← Matrix.toLin_mul]
    rfl

end LocalDensityMass.RepresentationOrbit
