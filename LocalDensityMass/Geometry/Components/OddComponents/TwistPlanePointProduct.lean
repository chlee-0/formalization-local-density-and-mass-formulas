import LocalDensityMass.Geometry.Components.OddComponents.TwistInvolutionPoint

/-! The existing integral reflection fold as an equality in the whole point group. -/
noncomputable section

open Matrix

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)

local notation "M" => multiHyperbolicSum D L t
local notation "hπ" => D.uniformizer_irreducible.ne_zero

private theorem twistPlanePoint_unit (j : Fin k) :
    IsUnit ((M).integralQValue D.uniformizer (t j) (twistVector D L t j)) := by
  rw [twistVector_integralQValue]
  exact isUnit_one

/-- The reflection at the normalized unit vector on one added plane. -/
def twistPlaneReflectionPoint (j : Fin k) : NaiveOrthogonal.Point (M).gram A :=
  (M).integralReflectionNaivePoint D.uniformizer (t j) hπ (twistVector D L t j)
    (twistPlanePoint_unit D L t j)

private theorem twistPlanePointProduct_apply (indices : List (Fin k)) (x : Fin (n+2*k) → A) :
    ((indices.reverse.map (twistPlaneReflectionPoint D L t)).prod).matrix *ᵥ x =
      (indices.foldr (fun j e =>
        ((M).integralReflection D.uniformizer (t j) hπ (twistVector D L t j)
          (twistPlanePoint_unit D L t j)).trans e)
        (QuadraticMap.IsometryEquiv.refl (M).Q)) x := by
  induction indices generalizing x with
  | nil =>
    simp [List.reverse_nil, List.map_nil, List.prod_nil, List.foldr_nil]
    rfl
  | cons j js ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.foldr_cons,
      NaiveOrthogonal.Point.mul_matrix, ← Matrix.mulVec_mulVec]
    have h := (M).integralReflectionNaivePoint_apply D.uniformizer (t j) hπ
      (twistVector D L t j) (twistPlanePoint_unit D L t j) x
    change (twistPlaneReflectionPoint D L t j).matrix *ᵥ x =
      (M).reflectionLinear D.uniformizer (t j) hπ (twistVector D L t j)
        (twistPlanePoint_unit D L t j) x at h
    rw [h, ih]
    rfl

/-- The twist involution is the product in the integral point group.
Point multiplication applies the right factor first, so the matrix product uses
the reverse of the order in the integral-isometry fold. -/
theorem twistInvolutionNaivePoint_eq_planeProduct :
    twistInvolutionNaivePoint D L t =
      ((List.ofFn fun j : Fin k => j).reverse.map (twistPlaneReflectionPoint D L t)).prod := by
  apply NaiveOrthogonal.Point.matrix_injective
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (twistInvolutionNaivePoint D L t).matrix *ᵥ x = _
  rw [← (M).originalPointIsometry_apply, originalPointIsometry_twistInvolutionNaivePoint,
    twistInvolution_eq_prod]
  exact (twistPlanePointProduct_apply D L t (List.ofFn fun j : Fin k => j) x).symm

end LocalDensityMass.BasedLattice
