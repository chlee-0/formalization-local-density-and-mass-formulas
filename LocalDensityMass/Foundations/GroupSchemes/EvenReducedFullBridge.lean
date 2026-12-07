import LocalDensityMass.Geometry.Residual.EvenResidualCorrection
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Same even reduced factor and full coordinate ring. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Even full group is smooth and has zero entire nilradical. -/
theorem residualEvenQuadratic_nilradical (i : ℕ) (he : Even (L.residualDimension D i)) :
    nilradical (L.residualQuadraticRing D i) = ⊥ := by
  letI : Algebra.Smooth κ (L.residualQuadraticRing D i) := L.residualEvenQuadraticRing_smooth D i he
  letI : IsReduced (L.residualQuadraticRing D i) := SmoothFieldReduced.reduced (K := κ)
  exact nilradical_eq_zero (L.residualQuadraticRing D i)

/-- The even reduced ring is canonically the same entire full ring. -/
def residualEvenReducedFullAlgEquiv (i : ℕ) (he : Even (L.residualDimension D i)) :
    L.residualReducedQuadraticRing D i ≃ₐ[κ] L.residualQuadraticRing D i :=
  (Ideal.quotientEquivAlgOfEq κ (L.residualEvenQuadratic_nilradical D i he)).trans
    (AlgEquiv.quotientBot κ (L.residualQuadraticRing D i))

/-- Every full coordinate is recovered through the nilradical quotient. -/
theorem residualEvenReducedFullAlgEquiv_quotient (i : ℕ)
    (he : Even (L.residualDimension D i)) (x : L.residualQuadraticRing D i) :
    L.residualEvenReducedFullAlgEquiv D i he (L.residualReducedQuadraticQuotient D i x) = x := by
  change AlgEquiv.quotientBot κ (L.residualQuadraticRing D i)
    (Ideal.quotientEquivAlgOfEq κ (L.residualEvenQuadratic_nilradical D i he)
      (Ideal.Quotient.mk (nilradical (L.residualQuadraticRing D i)) x)) = x
  rw [Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.quotientBot_mk]

/-- The entire inverse is the quotient map, with no chosen replacement. -/
theorem residualEvenReducedFullAlgEquiv_symm (i : ℕ)
    (he : Even (L.residualDimension D i)) :
    (L.residualEvenReducedFullAlgEquiv D i he).symm.toAlgHom =
      L.residualReducedQuadraticQuotient D i := by
  apply AlgHom.ext
  intro x
  apply (L.residualEvenReducedFullAlgEquiv D i he).injective
  exact ((L.residualEvenReducedFullAlgEquiv D i he).apply_symm_apply x).trans
    (L.residualEvenReducedFullAlgEquiv_quotient D i he x).symm

end LocalDensityMass.BasedLattice
