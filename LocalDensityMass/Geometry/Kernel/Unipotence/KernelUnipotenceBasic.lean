import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Foundations.HopfAlgebras.GeometricCoactionInvariant
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth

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
local instance representationInvariantSourceGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance representationInvariantSourceAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance representationInvariantSourceFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Every nonzero finite-dimensional U scheme representation
has an nonzero residue field whole coaction invariant. Its scalar point
hom and exact operator square are derived, not supplied as certificates. -/
theorem reducedKernelSchemeRepresentation_invariant
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.residualReducedKernelObject D m hm) b) :
    ∃ v : V, v ≠ 0 ∧ SchemeLinear.coaction (L.residualReducedKernelObject D m hm) b r v =
      v ⊗ₜ[κ] (1 : SchemeLinear.coordinateRing (L.residualReducedKernelObject D m hm)) := by
  let E := L.residualReducedKernelObject D m hm
  letI : Module.Finite κ V := Module.Finite.of_basis b
  exact L.reducedKernelCoaction_common_invariant D m hm (AlgebraicClosure κ)
    (SchemeLinear.coaction E b r) (SchemeLinear.operators E b r (AlgebraicClosure κ))
    (fun p => SchemeLinear.operators_coaction E b r (AlgebraicClosure κ) p)


/-- Same U is unipotent in the UNIVERSAL finite-dimensional
rational scheme-representation definition. No Milne/unipotence certificate. -/
theorem residualReducedKernel_unipotent :
    SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) := by
  intro V _ _ _ _ N b r
  exact L.reducedKernelSchemeRepresentation_invariant D m hm b r


/-- The reduced kernel is smooth and unipotent in
the universal rational scheme-representation definition, over residue field. -/
theorem lattice_residualReducedKernel_smooth_unipotent :
    Smooth (L.residualReducedKernelObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.residualReducedKernelObject D m hm) :=
  ⟨L.residualReducedKernelProjection_smooth D m hm,
    L.residualReducedKernel_unipotent D m hm⟩

end LocalDensityMass.BasedLattice
