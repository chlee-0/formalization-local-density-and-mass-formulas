import LocalDensityMass.Foundations.GroupSchemes.WholeRhoModelIso
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance densityResidueRingCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance densityResidueRingAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m

/-- Direct integral-model and residue-tensor point correspondence. -/
def densityResiduePointsEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.wholeRhoFibreRing D →ₐ[A] κ) ≃
      (AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  change (L.wholeRhoFibreRing D →ₐ[A] κ) ≃
    (AffineEtaleReduction.affine (A := κ) κ ⟶
      AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))
  exact (AlgEquiv.arrowCongr (L.wholeRhoSourceAlgEquiv D m hm) (AlgEquiv.refl)).trans
    ((AlgHom.liftEquiv A κ (L.geometricDilatationStage D m).carrier κ).trans
      (AffineEtaleReduction.coordinatesEquiv (L.componentResidueRing D m)).symm)

end LocalDensityMass.BasedLattice
