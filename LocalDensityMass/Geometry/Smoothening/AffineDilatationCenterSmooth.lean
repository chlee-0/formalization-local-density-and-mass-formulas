import LocalDensityMass.Geometry.Smoothening.AffineDilatationGenericFiber
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! Smooth geometric reduction centers of the subgroup chains. Reducedness,
finite presentation and the given center group are derived, without a smooth-center
or termination certificate. The cached group-smoothness theorem is used literally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonObj CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]
attribute [local instance] Over.cartesianMonoidalCategory

namespace GeometricGroup
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
  [GrpObj (affine (A := A) R)]
variable (K : Type u) [Field K] [Algebra A K] [IsAlgClosed K]

/-- The same geometric evaluation quotient is smooth, using its reduced
finite-type coordinate algebra and the already constructed categorical group. -/
theorem projection_smooth : Smooth (centerObject (A := A) R K).hom := by
  letI : Algebra.FinitePresentation K (CenterRing (A := A) R K) :=
    Algebra.FinitePresentation.of_finiteType (R := K) (A := CenterRing (A := A) R K) |>.mp inferInstance
  letI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (CenterRing (A := A) R K))) :=
    inferInstance
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K))))
  letI : GrpObj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K))))) :=
    groupObject (A := A) R K
  letI : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  -- The former helper is private in Mathlib. This argument follows
  -- Mathlib/AlgebraicGeometry/Group/Smooth.lean, Andrew Yang, Apache-2.0;

  let f := Spec.map (CommRingCat.ofHom (algebraMap K (CenterRing (A := A) R K)))
  change Smooth f
  have := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty (Spec (CommRingCat.of (CenterRing (A := A) R K))) :=
    ⟨η[Over.mk f].1 (IsLocalRing.closedPoint _)⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro H
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints H f.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ f.smoothLocus, hyc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.2.isLocallyClosed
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
  rw! [← hα', ← α.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    show α.hom.left ≫ f = f from α.hom.w] at hy
  exact hx hy

end GeometricGroup

namespace Chain
variable [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- Every stage supplies a smooth geometric center for its next step. -/
theorem geometricCenter_smooth (m : ℕ) :
    Smooth (GeometricGroup.centerObject (A := A) (stage F k K hk π hker hπ G m).carrier K).hom :=
  GeometricGroup.projection_smooth (stage F k K hk π hker hπ G m).carrier K

end Chain
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Residue data and the stage group give smoothness of its same
geometric evaluation center, with no smoothness or group hypothesis supplied. -/
theorem geometricDilatationStage_center_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    Smooth (GeometricGroup.centerObject (A := A) (L.geometricDilatationStage D m).carrier
      (AlgebraicClosure κ)).hom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact GeometricGroup.projection_smooth (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

end LocalDensityMass.BasedLattice
