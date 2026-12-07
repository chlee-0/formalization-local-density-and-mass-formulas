import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedOrbit
import LocalDensityMass.Foundations.FlatDescent.AffineGroupFlatNeighborhood
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedFieldPointsBasic
import Mathlib.AlgebraicGeometry.Noetherian

/-! Finite-type geometry and constructibility of the scalar-saturated image.
No target group law, reducedness, locally closed image or covering is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
  (b : Basis (Fin n) k V)

/-- The EXISTING inverse-matrix GL1 presentation is finite type. -/
theorem scalarObject_finiteType : LocallyOfFiniteType (Unitriangular.glObject k 1).hom :=
  NaiveOrthogonal.projection_locallyOfFiniteType 0

/-- Pullback geometry, without a Gamma-product identification. -/
theorem saturatedSource_geometry (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom] :
    IsAffine (Unitriangular.glObject k 1 ⊗ E).left ∧
      LocallyOfFiniteType (Unitriangular.glObject k 1 ⊗ E).hom := by
  letI := scalarObject_finiteType (k := k)
  letI : IsAffine (Unitriangular.glObject k 1).left := by
    change IsAffine (Spec (.of (NaiveOrthogonal.Ring (0 : Matrix (Fin 1) (Fin 1) k))))
    infer_instance
  letI : IsAffineHom E.hom := isAffineHom_of_isAffine E.hom
  change IsAffine (pullback (Unitriangular.glObject k 1).hom E.hom) ∧
    LocallyOfFiniteType (pullback.fst _ _ ≫ (Unitriangular.glObject k 1).hom)
  exact ⟨inferInstance, inferInstance⟩

include b in
/-- Finite type of the same Sym(Vdual), via the already proved dual-basis equivalence. -/
theorem symmetricCone_finiteType : LocallyOfFiniteType (symmetricCone (k := k) (V := V)).hom := by
  letI : Algebra.FiniteType k (SymmetricAlgebra k (Module.Dual k V)) :=
    Algebra.FiniteType.of_surjective (dualSymmetricEquiv b).symm.toAlgHom
      (dualSymmetricEquiv b).symm.surjective
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance saturatedImageGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance saturatedImageSourceAffine : IsAffine (Unitriangular.glObject k 1 ⊗ E).left :=
  (saturatedSource_geometry E).1
local instance saturatedImageSourceFT : LocallyOfFiniteType (Unitriangular.glObject k 1 ⊗ E).hom :=
  (saturatedSource_geometry E).2
local instance saturatedImageConeAffine : IsAffine (symmetricCone (k := k) (V := V)).left := by
  change IsAffine (Spec (.of (SymmetricAlgebra k (Module.Dual k V))))
  infer_instance
/-- Finite type of the entire orbit morphism. -/
theorem saturatedConeOrbit_finiteType : LocallyOfFiniteType (saturatedConeOrbit b E r v).left :=
  AffineGroupFlatNeighborhood.map_finiteType _

theorem saturatedConeOrbit_finitePresentation :
    LocallyOfFinitePresentation (saturatedConeOrbit b E r v).left :=
  by
    letI := symmetricCone_finiteType b
    exact AffineGroupFlatNeighborhood.map_finitePresentation _

/-- Chevalley's theorem applies to ALL scheme points of the honest saturated image. -/
theorem saturatedConeOrbit_constructible :
    IsConstructible (Set.range (saturatedConeOrbit b E r v).left) :=
  by
    letI := symmetricCone_finiteType b
    exact AffineGroupFlatNeighborhood.image_constructible _

/-- Punctured target finite type, using its open inclusion. -/
theorem puncturedCone_finiteType : LocallyOfFiniteType (puncturedCone b).hom := by
  letI := symmetricCone_finiteType b
  change LocallyOfFiniteType ((puncturedConeOpen b).ι ≫ _)
  infer_instance

variable (hv : PrimitiveProjective.Primitive v)

theorem saturatedPuncturedOrbit_finiteType :
    LocallyOfFiniteType (saturatedPuncturedOrbit b E r v hv).left :=
  AffineGroupFlatNeighborhood.map_finiteType _

theorem saturatedPuncturedOrbit_finitePresentation :
    LocallyOfFinitePresentation (saturatedPuncturedOrbit b E r v hv).left := by
  letI := puncturedCone_finiteType b
  letI : IsLocallyNoetherian (puncturedCone b).left :=
    @LocallyOfFiniteType.isLocallyNoetherian _ (Spec (.of k)) (puncturedCone b).hom inferInstance inferInstance
  letI := saturatedPuncturedOrbit_finiteType b E r v hv
  infer_instance

/-- The punctured image is exactly the inverse image of the old whole cone image. -/
theorem saturatedPuncturedOrbit_range :
    Set.range (saturatedPuncturedOrbit b E r v hv).left =
      (puncturedConeInclusion b).left ⁻¹' Set.range (saturatedConeOrbit b E r v).left := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,(congrArg (fun f => f.left p) (saturatedPuncturedOrbit_triangle b E r v hv)).symm⟩
  · rintro ⟨p,hp⟩
    refine ⟨p, (puncturedConeOpen b).ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f => f.left p) (saturatedPuncturedOrbit_triangle b E r v hv)).trans hp

theorem saturatedPuncturedOrbit_constructible :
    IsConstructible (Set.range (saturatedPuncturedOrbit b E r v hv).left) := by
  rw [saturatedPuncturedOrbit_range]
  exact (puncturedConeInclusion b).left.isConstructible_preimage (saturatedConeOrbit_constructible b E r v)

end LocalDensityMass.RepresentationProjectiveCharts

namespace LocalDensityMass.SaturatedImageGeometry
open AffineEtaleReduction
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left] [IsAffine H.left]

/-- The rational scheme point retains its entire global-coordinate kernel. -/
theorem point_prime (p : affine (A := k) k ⟶ H) :
    (p ≫ (ComponentAffine.globalIso H).hom).left (IsLocalRing.closedPoint k) =
      GeometricImagePoint.prime (coordinates (NaiveOrthogonal.globalRing H)
        (p ≫ (ComponentAffine.globalIso H).hom)) := by
  conv_lhs => rw [← affineMap_coordinates (NaiveOrthogonal.globalRing H) (p ≫ (ComponentAffine.globalIso H).hom)]
  rw [show IsLocalRing.closedPoint k = GeometricImagePoint.prime (AlgHom.id k k) from Subsingleton.elim _ _]
  rfl

/-- Image membership lifts an entire rational scheme point. No target group. -/
theorem point_image_iff [IsAlgClosed k] [LocallyOfFiniteType G.hom]
    (f : G ⟶ H) (p : affine (A := k) k ⟶ H) :
    p.left (IsLocalRing.closedPoint k) ∈ Set.range f.left ↔
      ∃ q : affine (A := k) k ⟶ G, q ≫ f = p := by
  constructor
  · rintro ⟨x,hx⟩
    letI := ComponentAffine.globalFiniteType G
    let φ := NaiveOrthogonal.globalPullback f
    let ε := coordinates (NaiveOrthogonal.globalRing H) (p ≫ (ComponentAffine.globalIso H).hom)
    have hp : GeometricImagePoint.prime ε ∈ Set.range (affineMap φ).left := by
      refine ⟨(ComponentAffine.globalIso G).hom.left x,?_⟩
      have h := congrArg (fun t => t.left x) (AffineFieldFlat.coordinate_square f)
      change (affineMap φ).left ((ComponentAffine.globalIso G).hom.left x) =
        (ComponentAffine.globalIso H).hom.left (f.left x) at h
      rw [h,hx]
      exact point_prime p
    obtain ⟨ψ,hψ⟩ := (GeometricImagePoint.image_iff_lift φ ε).mp hp
    refine ⟨affineMap ψ ≫ (ComponentAffine.globalIso G).inv,?_⟩
    apply (cancel_mono (ComponentAffine.globalIso H).hom).mp
    rw [Category.assoc,Category.assoc,← AffineFieldFlat.coordinate_expression f,
      ← affineMap_comp,hψ]
    exact affineMap_coordinates _ _
  · rintro ⟨q,rfl⟩
    exact ⟨q.left (IsLocalRing.closedPoint k),rfl⟩
end LocalDensityMass.SaturatedImageGeometry

namespace LocalDensityMass.RepresentationProjectiveCharts
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
local instance saturatedLiftGLGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0

/-- Every rational point in the cone image has scalar and group parameters. -/
theorem saturatedConeOrbit_point_image_iff
    (q : AffineEtaleReduction.affine (A := k) k ⟶ symmetricCone (k := k) (V := V)) :
    q.left (IsLocalRing.closedPoint k) ∈ Set.range (saturatedConeOrbit b E r v).left ↔
      ∃ (s : AffineEtaleReduction.affine (A := k) k ⟶ Unitriangular.glObject k 1)
        (p : AffineEtaleReduction.affine (A := k) k ⟶ E),
        lift s p ≫ saturatedConeOrbit b E r v = q := by
  letI := (saturatedSource_geometry E).1
  letI := (saturatedSource_geometry E).2
  letI : IsAffine (symmetricCone (k := k) (V := V)).left := by
    change IsAffine (Spec (.of (SymmetricAlgebra k (Module.Dual k V))))
    infer_instance
  rw [SaturatedImageGeometry.point_image_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w ≫ fst _ _,w ≫ snd _ _,by simpa only [lift_comp_fst_snd] using hw⟩
  · rintro ⟨s,p,h⟩
    exact ⟨lift s p,h⟩

/-- The same whole rational lifting holds in the punctured cone. -/
theorem saturatedPuncturedOrbit_point_image_iff (hv : PrimitiveProjective.Primitive v)
    (q : AffineEtaleReduction.affine (A := k) k ⟶ puncturedCone b) :
    q.left (IsLocalRing.closedPoint k) ∈ Set.range (saturatedPuncturedOrbit b E r v hv).left ↔
      ∃ (s : AffineEtaleReduction.affine (A := k) k ⟶ Unitriangular.glObject k 1)
        (p : AffineEtaleReduction.affine (A := k) k ⟶ E),
        lift s p ≫ saturatedPuncturedOrbit b E r v hv = q := by
  rw [saturatedPuncturedOrbit_range]
  change (q ≫ puncturedConeInclusion b).left (IsLocalRing.closedPoint k) ∈
    Set.range (saturatedConeOrbit b E r v).left ↔ _
  rw [saturatedConeOrbit_point_image_iff]
  constructor
  · rintro ⟨s,p,h⟩
    refine ⟨s,p,(cancel_mono (puncturedConeInclusion b)).mp ?_⟩
    rw [Category.assoc,saturatedPuncturedOrbit_triangle]
    exact h
  · rintro ⟨s,p,h⟩
    refine ⟨s,p,?_⟩
    rw [← h,Category.assoc,saturatedPuncturedOrbit_triangle]
end LocalDensityMass.RepresentationProjectiveCharts
