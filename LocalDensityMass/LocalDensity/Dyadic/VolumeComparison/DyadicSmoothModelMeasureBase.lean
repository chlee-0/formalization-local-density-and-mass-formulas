import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.LocalDensity.Dyadic.ResiduePointEquivalence
import LocalDensityMass.LocalDensity.Dyadic.FirstResiduePoints

/-! The reductions and the two point comparisons used for Cho volume. -/

noncomputable section

open CategoryTheory
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Manuscript.Section08

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The whole Cho reduction at depth `k + 1`. -/
abbrev smoothModelReduction (k : ℕ) (x : L.wholeRhoFibreRing D →ₐ[A] A) :
    L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer (k + 1) :=
  (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ (k + 1)})).comp x

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- The terminal comparison identifies whole Cho points with integral
matrix isometries. -/
def integralPointIsometryEquiv :
    (L.wholeRhoFibreRing D →ₐ[A] A) ≃ NaiveOrthogonal.Point L.gram A :=
  (L.densityStagePointEquiv D m hm A).trans
    (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m A)

/-- Depth one labels are the rational points of the terminal special fibre. -/
def smoothModelResidueLabelEquiv :
    (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) ≃
      (affine (A := κ) κ ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.densityFirstResiduePointEquiv D).trans
    (L.densityResiduePointsEquiv D m hm)

end LocalDensityMass.Manuscript.Section08
