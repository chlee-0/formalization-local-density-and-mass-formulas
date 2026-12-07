import LocalDensityMass.Geometry.Residual.IdentityResidualSmoothSmoothness
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFiniteness
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFixedFieldDescent

/-! Whole Q-kernel has a finite etale GLOBAL coordinate algebra.
The affine scheme is retained. No caller finiteness/reduction hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Finite etaleness of the entire global algebra of the same whole Q-kernel,
using its finite coordinate producer and obtained by the tangent-space criterion whole reducedness. -/
theorem quotientWholeKernel_global_finiteEtale_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ)) :
    Module.Finite κ (NaiveOrthogonal.globalRing (L.quotientResidualIdentityKernelObject D m hm)) ∧
      Algebra.Etale κ (NaiveOrthogonal.globalRing (L.quotientResidualIdentityKernelObject D m hm)) := by
  let K := L.quotientResidualIdentityKernelObject D m hm
  letI : IsAffine K.left := (L.quotientResidualIdentityKernel_geometry D m hm).1
  letI : Module.Finite κ (NaiveOrthogonal.globalRing K) := L.quotientResidualIdentityKernel_global_finite D m hm
  letI : IsReduced K.left := L.quotientWholeKernel_reduced_of_smoothness D m hm Smoothness
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing K) := inferInstance
  exact ⟨inferInstance, finiteReduced_etale⟩
end LocalDensityMass.BasedLattice
