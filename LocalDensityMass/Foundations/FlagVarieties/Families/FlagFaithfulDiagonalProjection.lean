import LocalDensityMass.Foundations.FlagVarieties.Families.FaithfulDiagonalProjectionGeometry
import LocalDensityMass.Foundations.FlagVarieties.Families.FaithfulDiagonalKernel
import LocalDensityMass.Foundations.FlagVarieties.Families.FaithfulDiagonalKernelEmbedding

/-! A DISTINCT faithful diagonal image and its WHOLE native kernel.
The old Chevalley image/projection and its kernel remain unchanged. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "B" => BorelSubgroup.Candidate.object (B0)
attribute [local instance]
  faithfulProjectionBorelFinite faithfulProjectionBorelSolvable
  faithfulProjectionBorelCoordinateGroup faithfulProjectionBorelCoordinateFinite
local notation "bF" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing B)
attribute [local instance] faithfulImageScalarGroup

/-- SAME Borel supplies its faithful basis and whole triangularity internally.
Its DISTINCT flat surjective group projection has a WHOLE native kernel with actual CLOSED UT embedding. -/
theorem quotientFieldBorelFaithfulDiagonal_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (AffineCoordinateModel.space K B),
    ∃ ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B),
      TriangularPoints.upper (TriangularCharacters.arrays B bF c
        (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays B bF c
        (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse,
      letI := L.quotientFieldBorelFaithfulDiagonalGroup D m hm K c ht
      let q := L.quotientFieldBorelFaithfulDiagonalProjection D m hm K c ht
      letI : IsMonHom q := L.quotientFieldBorelFaithfulDiagonalProjection_group D m hm K c ht
      letI := GroupSchemeKernel.groupObject q
      IsMonHom q ∧ Flat q.left ∧ Surjective q.left ∧
      Unitriangular.HasClosedGroupEmbedding (GroupSchemeKernel.object q) ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B),
        p ≫ q = 1 ↔ ∃! z : X ⟶ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).object,
          z ≫ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).inclusion = p := by
  refine Exists.imp ?_ (SchemeLinear.solvable_coordinate_triangular_basis B)
  intro N hN
  refine Exists.imp ?_ hN
  intro c ht
  refine ⟨ht, ?_⟩
  have hflat := L.quotientFieldBorelFaithfulDiagonalProjection_flat_surjective D m hm K c ht
  refine ⟨?_, hflat.1, hflat.2.1, ?_, ?_⟩
  · exact L.quotientFieldBorelFaithfulDiagonalProjection_group D m hm K c ht
  · exact L.diagonal_kernel_hasClosedGroupEmbedding D m hm K c ht
  · exact L.quotientFieldBorelFaithfulDiagonal_kernel_iff D m hm K c ht
end LocalDensityMass.BasedLattice
