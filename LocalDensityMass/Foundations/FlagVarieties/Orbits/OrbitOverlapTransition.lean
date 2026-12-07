import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitSliceOverlap
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairLocalized
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

/-! Categorical quotient by the same chart Borel right action.
Arbitrary target schemes over K, without a supplied descent certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] overlapCentralQGroup overlapCentralQAffine overlapCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] overlapFieldQGroup overlapFieldQAffine overlapFieldQFT
open RepresentationProjectiveCharts TopologicalSpace
variable [IsAlgClosed K]
attribute [local instance] overlapGLGroup overlapOrbitMono overlapChartMono
  overlapSourceAffine overlapSourceFlat overlapSourceSurjective
  overlapOppositeAffine overlapOppositeFlat overlapOppositeSurjective

variable (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))

/-- Specialize the already proved arbitrary-target whole factor. -/
def quotientFieldBorelOrbitOverlapTransition : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ⟶ (L.quotientFieldBorelOrbitOverlap D m hm K j i) :=
  L.quotientFieldBorelOrbitOverlapQuotientFactor D m hm K i j (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j)
    (L.quotientFieldBorelOrbitOverlapOppositeSource_right_invariant D m hm K i j)

theorem quotientFieldBorelOrbitOverlapTransition_source : (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j) = (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) :=
  by
  have hd : L.quotientFieldBorelOrbitOverlapTransition D m hm K i j =
      L.quotientFieldBorelOrbitOverlapQuotientFactor D m hm K i j (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapOppositeSource_right_invariant D m hm K i j) := rfl
  exact (congrArg (fun b => (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ b) hd).trans
    (L.quotientFieldBorelOrbitOverlapQuotientFactor_triangle D m hm K i j (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapOppositeSource_right_invariant D m hm K i j))

def quotientFieldBorelOrbitOverlapTransitionInverse : (L.quotientFieldBorelOrbitOverlap D m hm K j i) ⟶ (L.quotientFieldBorelOrbitOverlap D m hm K i j) :=
  L.quotientFieldBorelOrbitOverlapOppositeQuotientFactor D m hm K i j (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)
    (L.quotientFieldBorelOrbitOverlapSource_right_invariant D m hm K i j)

theorem quotientFieldBorelOrbitOverlapTransitionInverse_source : (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapTransitionInverse D m hm K i j) = (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) :=
  by
  have hd : L.quotientFieldBorelOrbitOverlapTransitionInverse D m hm K i j =
      L.quotientFieldBorelOrbitOverlapOppositeQuotientFactor D m hm K i j (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource_right_invariant D m hm K i j) := rfl
  exact (congrArg (fun b => (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ b) hd).trans
    (L.quotientFieldBorelOrbitOverlapOppositeQuotientFactor_triangle D m hm K i j (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource_right_invariant D m hm K i j))

def quotientFieldBorelOrbitOverlapTransitionIso : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ≅ (L.quotientFieldBorelOrbitOverlap D m hm K j i) where
  hom := L.quotientFieldBorelOrbitOverlapTransition D m hm K i j
  inv := L.quotientFieldBorelOrbitOverlapTransitionInverse D m hm K i j
  hom_inv_id := by
    apply AffineCoverMorphismDescent.hom_ext (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)
    rw [← Category.assoc,L.quotientFieldBorelOrbitOverlapTransition_source,L.quotientFieldBorelOrbitOverlapTransitionInverse_source,Category.comp_id]
  inv_hom_id := by
    apply AffineCoverMorphismDescent.hom_ext (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j)
    rw [← Category.assoc,L.quotientFieldBorelOrbitOverlapTransitionInverse_source,L.quotientFieldBorelOrbitOverlapTransition_source,Category.comp_id]

theorem quotientFieldBorelOrbitOverlapTransition_old :
    (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapToChart D m hm K j i) = (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j) ≫ (overlapSchemeIso (k := K) i j).hom := by
  apply AffineCoverMorphismDescent.hom_ext (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)
  rw [← Category.assoc,L.quotientFieldBorelOrbitOverlapTransition_source,
    (L.quotientFieldBorelOrbitOverlapOppositeSource_projections D m hm K i j).2,
    ← Category.assoc,(L.quotientFieldBorelOrbitOverlapSource_projections D m hm K i j).2]
  rfl

/-- A whole regular scalar, not a choice on field points. -/
def quotientFieldBorelOrbitOverlapScalarSourceCorrection : (L.quotientFieldBorelPairSource D m hm K i j) ⟶ Unitriangular.glObject K 1 :=
  (((L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) ≫ fst _ _)⁻¹ * (((L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K j)) ≫ fst _ _)

theorem quotientFieldBorelOrbitOverlapScalarSourceCorrection_unit :
    scalarUnitEquiv (L.quotientFieldBorelPairSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapScalarSourceCorrection D m hm K i j) =
      coneCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) i ((L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelCoordinateRestriction D m hm K i)) *
        (coneCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) j ((L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelCoordinateRestriction D m hm K j)))⁻¹ := by
  have hl : scalarUnitEquiv (L.quotientFieldBorelPairSource D m hm K i j) (((L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) ≫ fst _ _) =
      (coneCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) i ((L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelCoordinateRestriction D m hm K i)))⁻¹ := by
    rw [Category.assoc,scalarUnitEquiv_precompose,L.quotientFieldBorelOrbitSourceCorrection_unit,
      map_inv,← coneCoordinateUnit_precompose]
  have hr : scalarUnitEquiv (L.quotientFieldBorelPairSource D m hm K i j) (((L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K j)) ≫ fst _ _) =
      (coneCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) j ((L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelCoordinateRestriction D m hm K j)))⁻¹ := by
    rw [Category.assoc,scalarUnitEquiv_precompose,L.quotientFieldBorelOrbitSourceCorrection_unit,
      map_inv,← coneCoordinateUnit_precompose]
  rw [quotientFieldBorelOrbitOverlapScalarSourceCorrection,map_mul,map_inv,hl,hr,inv_inv]

/-- Both OLD corrected source arrows differ by precisely this variable scalar. -/
theorem quotientFieldBorelOrbitOverlapScalarSourceCorrection_triangle :
    ((L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) * lift (L.quotientFieldBorelOrbitOverlapScalarSourceCorrection D m hm K i j) (1 : (L.quotientFieldBorelPairSource D m hm K i j) ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) = ((L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K j)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.mul_comp,lift_fst,quotientFieldBorelOrbitOverlapScalarSourceCorrection]
    exact mul_inv_cancel_left _ _
  · rw [MonObj.mul_comp,lift_snd,mul_one]
    rw [Category.assoc,Category.assoc,
      (L.quotientFieldBorelOrbitSourceCorrection_projections D m hm K i).2,
      (L.quotientFieldBorelOrbitSourceCorrection_projections D m hm K j).2,
      quotientFieldBorelPairLeftRestriction,quotientFieldBorelPairRightRestriction,
      orbitPairRestriction_inclusion,orbitPairRestriction_inclusion]

theorem quotientFieldBorelOrbitOverlapOppositeSource_reverse :
    (orbitPairReverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ≫ (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K j i) = (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) := by
  have hd : (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K j i) = (orbitPairReverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) j i) ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) := rfl
  have hrev := orbitPairReverse_inverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j
  exact (congrArg (fun b => (orbitPairReverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ≫ b) hd).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun b => b ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)) hrev).trans (Category.id_comp _)))

/-- The inverse is the same family transition with the indices reversed. -/
theorem quotientFieldBorelOrbitOverlapTransition_reverse :
    (L.quotientFieldBorelOrbitOverlapTransitionInverse D m hm K i j) = (L.quotientFieldBorelOrbitOverlapTransition D m hm K j i) := by
  letI := AffineCoverMorphismDescent.epi (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j)
  exact WholeOverlapComparison.inverse_of_source_reverse
    (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K j i) (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K j i)
    (orbitPairReverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)
    (L.quotientFieldBorelOrbitOverlapTransitionInverse D m hm K i j) (L.quotientFieldBorelOrbitOverlapTransition D m hm K j i)
    (L.quotientFieldBorelOrbitOverlapTransitionInverse_source D m hm K i j) rfl
    (L.quotientFieldBorelOrbitOverlapOppositeSource_reverse D m hm K i j)
    (L.quotientFieldBorelOrbitOverlapTransition_source D m hm K j i)

/-- Repeated coordinates give the identity on the self-overlap. -/
theorem quotientFieldBorelOrbitOverlapTransition_self : (L.quotientFieldBorelOrbitOverlapTransition D m hm K i i) = 𝟙 (L.quotientFieldBorelOrbitOverlap D m hm K i i) := by
  have hd : (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i i) = (orbitPairReverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i i) ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i i) := rfl
  have hrev := orbitPairReverse_self (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i
  have hq := hd.trans ((congrArg (fun b => b ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i i)) hrev).trans (Category.id_comp _))
  apply AffineCoverMorphismDescent.hom_ext (L.quotientFieldBorelOrbitOverlapSource D m hm K i i)
  exact (L.quotientFieldBorelOrbitOverlapTransition_source D m hm K i i).trans (hq.trans (Category.comp_id _).symm)

end LocalDensityMass.BasedLattice
