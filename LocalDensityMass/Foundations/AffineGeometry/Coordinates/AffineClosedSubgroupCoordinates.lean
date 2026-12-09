import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Whole coordinate quotients of closed affine subgroups and unique
all-scheme lifts, before any quotient-group or reducedness assertion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineClosedSubgroupCoordinates
universe u
variable {k : Type u} [Field k]
  {N G : Over (NaiveOrthogonal.Base (A := k))} [IsAffine N.left] [IsAffine G.left]
  (j : N ⟶ G) [IsClosedImmersion j.left]

omit [IsAffine N.left] in
/-- Closedness makes the entire Gamma coordinate map surjective. -/
theorem surjective : Function.Surjective (NaiveOrthogonal.globalPullback j) :=
  j.left.app_surjective ⊤ (isAffineOpen_top G.left)

omit [IsClosedImmersion j.left] in
/-- All-scheme point coordinates retain the whole subgroup triangle. -/
theorem point_coordinates (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ N) :
    NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
      ((q ≫ j) ≫ (ComponentAffine.globalIso G).hom) =
    (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing N) X
      (q ≫ (ComponentAffine.globalIso N).hom)).comp (NaiveOrthogonal.globalPullback j) := by
  rw [Category.assoc,← AffineFieldFlat.coordinate_square j,← Category.assoc,
    ComponentAffine.coordinates_spec_comp]

/-- Killing the whole defining ideal is equivalent to a unique lift
on every scheme test. Its global Gamma may be arbitrary. -/
theorem point_factor_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom ≤
      RingHom.ker (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
        (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
    ∃! q : X ⟶ N, q ≫ j = p := by
  letI : Mono j := Over.mono_of_mono_left j
  let f := NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
    (p ≫ (ComponentAffine.globalIso G).hom)
  constructor
  · intro hf
    let θ := AlgHom.liftOfSurjective (NaiveOrthogonal.globalPullback j) (surjective j) f hf
    let q : X ⟶ N := (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing N) X).symm θ ≫
      (ComponentAffine.globalIso N).inv
    have hqcoords : NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing N) X
        (q ≫ (ComponentAffine.globalIso N).hom) = θ := by
      simp only [q,Category.assoc,Iso.inv_hom_id,Category.comp_id,Equiv.apply_symm_apply]
    have hq : q ≫ j = p := by
      apply (cancel_mono (ComponentAffine.globalIso G).hom).mp
      apply (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X).injective
      rw [point_coordinates,hqcoords]
      exact AlgHom.liftOfSurjective_comp _ _ _ _
    refine ⟨q,hq,?_⟩
    intro q' hq'
    exact (cancel_mono j).mp (hq'.trans hq.symm)
  · rintro ⟨q,hq,_⟩ r hr
    have hc := point_coordinates j X q
    rw [hq] at hc
    change f r = 0
    change NaiveOrthogonal.globalPullback j r = 0 at hr
    change (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing G) X
      (p ≫ (ComponentAffine.globalIso G).hom)) r = 0
    rw [hc,AlgHom.comp_apply,hr,map_zero]
end LocalDensityMass.AffineClosedSubgroupCoordinates
