import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Henselian

/-! Group translations propagate one nonempty smooth neighborhood over
an algebraically closed field. No reducedness premise is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.GroupSmoothFromNeighborhood
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {G : Scheme.{u}}
variable (f : G ⟶ Spec (.of K)) [LocallyOfFinitePresentation f] [GrpObj (Over.mk f)]
attribute [local instance] Over.cartesianMonoidalCategory

open MonObj MonoidalCategory CartesianMonoidalCategory in
/-- ONE nonempty smooth locus suffices for whole group smoothness;
reducedness is not used to invent a smooth point. -/
theorem smooth_of_nonempty_smoothLocus (hy : (f.smoothLocus : Set G).Nonempty) : Smooth f := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty G := ⟨η[Over.mk f].1 (IsLocalRing.closedPoint _)⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro H
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints H f.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ f.smoothLocus, hyc⟩ :=
    nonempty_inter_closedPoints hy f.smoothLocus.2.isLocallyClosed
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).2
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).2
  let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫
    (GrpObj.mulRight (A := Over.mk f) y')
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have hα' : α.hom.left x = y := by
    have hp := congrArg (fun g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk f =>
      g.left (IsLocalRing.closedPoint K)) hα
    change α.hom.left (pointOfClosedPoint f x hxc (IsLocalRing.closedPoint K)) =
      pointOfClosedPoint f y hyc (IsLocalRing.closedPoint K) at hp
    exact (congrArg α.hom.left (pointOfClosedPoint_apply f x hxc (IsLocalRing.closedPoint K))).symm.trans
      (hp.trans (pointOfClosedPoint_apply f y hyc (IsLocalRing.closedPoint K)))
  have hp : α.hom.left ⁻¹ᵁ f.smoothLocus = f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    rw! [show α.hom.left ≫ f = f from α.hom.w]
    rfl
  have hmem : x ∈ α.hom.left ⁻¹ᵁ f.smoothLocus := by
    change α.hom.left x ∈ f.smoothLocus
    simpa only [hα'] using hy
  rw [hp] at hmem
  exact hx hmem

/-- A nonempty smooth OPEN IMMERSION into the group gives the needed smooth locus. -/
theorem smooth_of_open {U : Scheme.{u}} (j : U ⟶ G) [IsOpenImmersion j]
    [Smooth (j ≫ f)] [Nonempty U] : Smooth f := by
  apply smooth_of_nonempty_smoothLocus f
  obtain ⟨u⟩ := ‹Nonempty U›
  refine ⟨j u, ?_⟩
  have ht := (j ≫ f).smoothLocus_eq_top
  have hp := Scheme.Hom.preimage_smoothLocus_eq j f
  have hu : u ∈ (j ≫ f).smoothLocus := by rw [ht]; trivial
  rw [← hp] at hu
  exact hu

end LocalDensityMass.GroupSmoothFromNeighborhood
