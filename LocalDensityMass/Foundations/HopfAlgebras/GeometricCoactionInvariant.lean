import LocalDensityMass.Foundations.HopfAlgebras.CoactionInvariantDescent
import LocalDensityMass.Foundations.Representations.GeometricTwoGroupFixedVectors
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinatePointEquiv
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic

noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance invariantSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance invariantSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance invariantSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance invariantSourceReduced : IsReduced (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).2.2
local instance invariantCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))) :=
  AffineCoordinateModel.coordinateGroup κ _
local instance invariantCoordinateFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)) :=
  AffineCoordinateModel.coordinateFinite κ _

/-- General finite residue field coactions whose geometric point
representation and exact scalar square are displayed have a nonzero whole
invariant over kappa. Public coordinate application supplies both. -/
theorem reducedKernelCoaction_common_invariant
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    {V : Type u} [AddCommGroup V] [Module κ V] [Module.Finite κ V] [Nontrivial V]
    (δ : V →ₗ[κ] V ⊗[κ] NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))
    (ρ : (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) →*
      Module.End K (K ⊗[κ] V))
    (hρ : ∀ p, ρ p = CoactionInvariants.operator δ
      (AffineEtaleReduction.coordinates
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))
        (AffineCoordinateModel.pointCoordinates κ (L.residualReducedKernelObject D m hm) K p))) :
    ∃ v : V, v ≠ 0 ∧ δ v = v ⊗ₜ[κ] (1 : NaiveOrthogonal.globalRing
      (L.residualReducedKernelObject D m hm)) := by
  let R := NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm)
  letI : _root_.IsReduced R := inferInstance
  letI : _root_.IsReduced (K ⊗[κ] R) := FiniteFieldReducedTensor.reduced κ K R
  obtain ⟨z,hz,hfixed⟩ := L.reducedKernelGeometricRepresentation_common_fixed D m hm K ρ
  apply CoactionInvariants.invariant_of_geometric_fixed K δ
  refine ⟨z,hz,?_⟩
  intro p
  let e := AffineCoordinateModel.pointCoordinates κ (L.residualReducedKernelObject D m hm) K
  have h := hfixed (e.symm (AffineEtaleReduction.affineMap p))
  rw [hρ] at h
  change CoactionInvariants.operator δ
    (AffineEtaleReduction.coordinates R (e (e.symm (AffineEtaleReduction.affineMap p)))) z = z at h
  rw [e.apply_symm_apply,AffineEtaleReduction.coordinates_affineMap] at h
  exact h

end LocalDensityMass.BasedLattice
