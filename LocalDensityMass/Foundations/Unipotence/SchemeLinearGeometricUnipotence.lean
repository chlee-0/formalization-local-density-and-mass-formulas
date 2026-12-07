import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Foundations.Representations.GeometricTwoGroupFixedVectors
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic

/-! Geometric two-groups give universal rational unipotence over a
finite characteristic-two field. Whole invariant equations descend to k. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  [LocallyOfFiniteType E.hom] [IsReduced E.left]
  (hE : IsPGroup 2 (AffineEtaleReduction.affine (A := k) K ⟶ E))

include hE in
/-- Every finite-dimensional rational representation constructs a
nonzero base-field whole-coaction invariant from geometric orders.
No invariant, coaction, scalar-action or unipotence certificate is received. -/
theorem invariant_of_geometric_two_group
    {V : Type u} [AddCommGroup V] [Module k V] [Nontrivial V]
    {N : ℕ} (b : Basis (Fin N) k V) (r : Representation E b) :
    ∃ v : V, v ≠ 0 ∧ coaction E b r v = v ⊗ₜ[k] (1 : coordinateRing E) := by
  let R := coordinateRing E
  letI : Module.Finite k V := Module.Finite.of_basis b
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType E
  letI : _root_.IsReduced R := inferInstance
  letI : _root_.IsReduced (K ⊗[k] R) := FiniteFieldReducedTensor.reduced k K R
  obtain ⟨z,hz,hfix⟩ := AffineTwoGroupFixedVectors.common_fixed E (operators E b r K) hE
  apply CoactionInvariants.invariant_of_geometric_fixed K (coaction E b r)
  refine ⟨z,hz,?_⟩
  intro p
  have h := hfix (AffineEtaleReduction.affineMap p ≫ universalPoint E)
  rw [operators_coaction] at h
  simpa only [universalPoint,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    AffineEtaleReduction.coordinates_affineMap] using h

include hE in
/-- Universal rational scheme-representation unipotence is proved from whole
geometric point orders and reduced finite-type geometry, not assumed. -/
theorem unipotent_of_geometric_two_group : IsUnipotent E := by
  intro V _ _ _ _ N b r
  exact invariant_of_geometric_two_group E hE b r
end LocalDensityMass.SchemeLinear
