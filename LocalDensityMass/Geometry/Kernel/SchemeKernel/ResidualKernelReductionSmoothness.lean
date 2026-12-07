import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelSmoothSmoothness
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelTopology
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme

/-! Exact U=(ker phi)_red comparison AFTER whole-kernel dimension addition.
The canonical quotient map remains the entire inverse. The tangent-space criterion stays explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
local instance : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local notation "R" => NaiveOrthogonal.globalRing (L.residualKernelObject D m hm)

/-- Whole kernel coordinate ring is reduced from its Smoothness. -/
theorem residualKernel_global_reduced_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    _root_.IsReduced R := by
  letI := L.residualKernel_smooth_of_smoothness D m hm K Smoothness
  letI : Algebra.Smooth κ R :=
    AffineReducedField.global_smooth (L.residualKernelObject D m hm)
  exact SmoothFieldReduced.reduced (K := κ)

/-- The entire kernel nilradical vanishes. No pointwise substitute. -/
theorem residualKernel_nilradical_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    nilradical R = ⊥ := by
  letI := L.residualKernel_global_reduced_of_smoothness D m hm K Smoothness
  exact nilradical_eq_zero R

/-- Canonical equivalence between the U coordinates and whole kernel. -/
def residualKernelReductionEquivOfSmoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    (R ⧸ nilradical R) ≃ₐ[κ] R :=
  (Ideal.quotientEquivAlgOfEq κ (L.residualKernel_nilradical_of_smoothness D m hm K Smoothness)).trans
    (AlgEquiv.quotientBot κ R)

/-- Entire inverse is exactly the quotient hom on every coefficient. -/
theorem residualKernelReductionEquiv_symm_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    (L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness).symm.toAlgHom =
      Ideal.Quotient.mkₐ κ (nilradical R) := by
  apply AlgHom.ext
  intro b
  apply (L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness).injective
  have hmk : L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness
      (Ideal.Quotient.mk (nilradical R) b) = b := by
    change AlgEquiv.quotientBot κ R
      (Ideal.quotientEquivAlgOfEq κ (L.residualKernel_nilradical_of_smoothness D m hm K Smoothness)
        (Ideal.Quotient.mk (nilradical R) b)) = b
    rw [Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.quotientBot_mk]
  exact ((L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness).apply_symm_apply b).trans hmk.symm

/-- Same whole kernel and U, using the Gamma-Spec comparison. -/
def residualKernelReductionIsoOfSmoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    L.residualKernelObject D m hm ≅ L.residualReducedKernelObject D m hm :=
  (ComponentAffine.globalIso (L.residualKernelObject D m hm)) ≪≫
    AffineAdditiveTorsorScheme.affineIso κ
      (L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness)

/-- The entire inverse scheme map is the unchanged reduction inclusion. -/
theorem residualKernelReductionIso_inv_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    (L.residualKernelReductionIsoOfSmoothness D m hm K Smoothness).inv =
      L.residualReducedKernelInclusion D m hm := by
  change AffineEtaleReduction.affineMap
      (L.residualKernelReductionEquivOfSmoothness D m hm K Smoothness).symm.toAlgHom ≫
      (ComponentAffine.globalIso (L.residualKernelObject D m hm)).inv =
    AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ κ (nilradical R)) ≫
      (ComponentAffine.globalIso (L.residualKernelObject D m hm)).inv
  rw [L.residualKernelReductionEquiv_symm_of_smoothness D m hm K Smoothness]

/-- The forward map and same inclusion satisfy the whole kernel triangle. -/
theorem residualKernelReductionIso_hom_inclusion_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    (L.residualKernelReductionIsoOfSmoothness D m hm K Smoothness).hom ≫
      L.residualReducedKernelInclusion D m hm = 𝟙 _ := by
  rw [← L.residualKernelReductionIso_inv_of_smoothness D m hm K Smoothness]
  exact (L.residualKernelReductionIsoOfSmoothness D m hm K Smoothness).hom_inv_id

end LocalDensityMass.BasedLattice
