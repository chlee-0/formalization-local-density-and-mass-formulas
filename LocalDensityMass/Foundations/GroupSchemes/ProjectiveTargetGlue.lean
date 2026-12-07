import LocalDensityMass.Foundations.FlatDescent.ProjectiveTargetPullback
import Mathlib.AlgebraicGeometry.Gluing

/-! Gluing data for the charts.
No glued scheme or identification with projective space is defined here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- The same target pair inclusion, with its already proved open immersion. -/
def targetChartInclusion (i j : Fin n) :=
  (localizationInclusion (k := k) (coordinate (k := k) i j)).left

instance targetChartInclusion_open (i j : Fin n) :
    IsOpenImmersion (targetChartInclusion (k := k) i j) := localizationInclusion_isOpenImmersion _

/-- Exact image of the same target overlap inclusion. -/
theorem targetChartInclusion_range (i j : Fin n) :
    (targetChartInclusion (k := k) i j).opensRange =
      PrimeSpectrum.basicOpen (coordinate (k := k) i j) := by
  apply TopologicalSpace.Opens.ext
  exact localizationInclusion_range (k := k) (coordinate (k := k) i j)

/-- The diagonal overlap is the whole chart because its coordinate is1. -/
theorem targetChartInclusion_diagonal (i : Fin n) :
    IsIso (targetChartInclusion (k := k) i i) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  change Set.range (localizationInclusion (k := k) (coordinate (k := k) i i)).left = _
  rw [localizationInclusion_range,coordinate_self]
  exact congrArg (fun U : TopologicalSpace.Opens (PrimeSpectrum (chartRing (k := k) i)) => (U : Set (PrimeSpectrum (chartRing (k := k) i)))) PrimeSpectrum.basicOpen_one

/-- The same old diagonal transition is the whole identity map. -/
theorem transition_self (i : Fin n) :
    transition (k := k) i i = AlgHom.id k (overlapRing (k := k) i i) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) i i))
  apply chartHom_ext (k := k) i
  intro l
  change transition (k := k) i i (overlapCoordinate (k := k) i i l) = overlapCoordinate i i l
  rw [transition_coordinate]
  exact congrFun (ratios_of_one (overlapCoordinate (k := k) i i) i
    (overlapCoordinate_unit i i) (overlapCoordinate_self i i)) l

theorem overlapSchemeIso_self (i : Fin n) :
    (overlapSchemeIso (k := k) i i).hom.left = 𝟙 _ := by
  change (affineMap (transition (k := k) i i)).left = _
  rw [transition_self]
  exact Spec.map_id _

/-- Gluing transition on categorical target intersections. -/
def targetGlueTransition (i j l : Fin n) :
    pullback (targetChartInclusion (k := k) i j) (targetChartInclusion i l) ⟶
      pullback (targetChartInclusion (k := k) j l) (targetChartInclusion j i) :=
  targetIntersectionTransition (k := k) ![i,j,l] 0 1

/-- The factorization axiom is derived from the same pair transition. -/
theorem targetGlueTransition_fac (i j l : Fin n) :
    targetGlueTransition (k := k) i j l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (overlapSchemeIso (k := k) i j).hom.left :=
  targetIntersectionTransition_fac0 (k := k) ![i,j,l]

/-- Gluing cocycle. One fixed tuple avoids any unproved reindexing of localizations. -/
theorem targetGlueTransition_cocycle (i j l : Fin n) :
    targetGlueTransition (k := k) i j l ≫ targetGlueTransition j l i ≫ targetGlueTransition l i j = 𝟙 _ := by
  let t : Fin 3 → Fin n := ![i,j,l]
  have h0 : targetGlueTransition (k := k) i j l = targetIntersectionTransition t 0 1 := rfl
  have h1 : targetGlueTransition (k := k) j l i = targetIntersectionTransition t 1 2 := by
    apply (cancel_mono (pullback.snd (targetChartInclusion (k := k) l i) (targetChartInclusion l j))).mp
    exact (targetGlueTransition_fac (k := k) j l i).trans
      (targetIntersectionTransition_fac1 (k := k) t).symm
  have h2 : targetGlueTransition (k := k) l i j = targetIntersectionTransition t 2 0 := by
    apply (cancel_mono (pullback.snd (targetChartInclusion (k := k) i j) (targetChartInclusion i l))).mp
    exact (targetGlueTransition_fac (k := k) l i j).trans
      (targetIntersectionTransition_fac2 (k := k) t).symm
  rw [h0,h1,h2]
  change targetIntersectionTransition (k := k) t 0 1 ≫
    (targetIntersectionTransition t 1 2 ≫ targetIntersectionTransition t 2 0) = 𝟙 _
  exact (congrArg (fun f => targetIntersectionTransition (k := k) t 0 1 ≫ f)
    (targetIntersectionTransition_cocycle (k := k) t 1 2 0)).trans
      ((targetIntersectionTransition_cocycle (k := k) t 0 1 0).trans
        (targetIntersectionTransition_self (k := k) t 0))

/-- Full scheme gluing datum,retaining same charts/overlaps/inclusions/transitions.
This packages proofs. No gluing datum is accepted as an input certificate. -/
def targetChartGlueData : Scheme.GlueData.{u} where
  J := ULift.{u} (Fin n)
  U i := (affine (A := k) (chartRing (k := k) i.down)).left
  V ij := (affine (A := k) (overlapRing (k := k) ij.1.down ij.2.down)).left
  f i j := targetChartInclusion (k := k) i.down j.down
  f_mono i j := inferInstanceAs (Mono (targetChartInclusion (k := k) i.down j.down))
  f_id i := targetChartInclusion_diagonal (k := k) i.down
  t i j := (overlapSchemeIso (k := k) i.down j.down).hom.left
  t_id i := overlapSchemeIso_self (k := k) i.down
  t' i j l := targetGlueTransition (k := k) i.down j.down l.down
  t_fac i j l := targetGlueTransition_fac (k := k) i.down j.down l.down
  cocycle i j l := targetGlueTransition_cocycle (k := k) i.down j.down l.down
  f_open i j := targetChartInclusion_open (k := k) i.down j.down

end LocalDensityMass.RepresentationProjectiveCharts
