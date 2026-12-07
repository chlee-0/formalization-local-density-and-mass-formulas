import LocalDensityMass.Geometry.Residual.ResidualImage

/-! The divided norm of the projected one-head generator in Proposition 7.3. -/

noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- In the normalized constituent the form on W reads the reduction
of the half of the integral Gram value of the chosen representative. -/
theorem odd_quotientone_head_quadratic_readout
    (hno : ¬ L.VertexCondition D 0) (x : L.normLattice D.uniformizer 0)
    (a : A) (hx : L.Q x = 2 * a) :
    L.normImageQuadratic D 0 hno (L.normImageEquiv D 0 (Submodule.Quotient.mk x)) =
      D.reduction a := by
  rw [L.normImageQuadratic_equiv, L.noVertexQuadratic_mk]
  congr 1
  apply mul_left_cancel₀ (two_ne_zero : (2 : A) ≠ 0)
  simpa only [pow_zero, mul_one, hx] using L.integralQValue_spec D.uniformizer 0 x

/-- Apply the valuation equality from the orthogonal line to the quadratic value. A singular trailing Gram is included. -/
theorem odd_quotientone_head_quadratic_ne_zero_iff
    (hno : ¬ L.VertexCondition D 0) (x : L.normLattice D.uniformizer 0) (detC : A)
    (hdet : IsDiscreteValuationRing.addVal A detC =
      IsDiscreteValuationRing.addVal A (L.Q x)) :
    L.normImageQuadratic D 0 hno (L.normImageEquiv D 0 (Submodule.Quotient.mk x)) ≠ 0 ↔
      IsDiscreteValuationRing.addVal A detC = (D.ramificationIndex : ℕ∞) := by
  letI := L.residualModule D 0
  have hreadout :
      L.normImageQuadratic D 0 hno (L.normImageEquiv D 0 (Submodule.Quotient.mk x)) =
        L.residualQuadratic D 0 (Submodule.Quotient.mk x) := by
    rw [L.normImageQuadratic_equiv, L.noVertexQuadratic_mk, L.residualQuadratic_mk]
  rw [hreadout, hdet]
  simpa only [Nat.add_zero] using L.residualQuadratic_mk_ne_zero_iff D 0 x

end LocalDensityMass.BasedLattice
