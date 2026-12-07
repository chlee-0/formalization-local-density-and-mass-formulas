import LocalDensityMass.Foundations.AffineGeometry.Morphisms.NoetherianAffineGroupImage
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineNormalCokernel
import LocalDensityMass.Foundations.GroupSchemes.LeadingDepthIntersection

/-! Whole invariant quotients over an algebraically closed field.
Finite Hopf pieces inherit reducedness from the source. Their smooth
geometry supplies faithful flatness without a finite-base-field hypothesis.
No equality of the resulting whole kernel with the subgroup is claimed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.ClosedFieldAffineGroupImage
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom] [_root_.IsReduced (NaiveOrthogonal.globalRing G)]
  {B : Type u} [CommRing B] [Algebra k B]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom f]
  (hf : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f))

local instance pieceGroup (s : Finset B) : GrpObj
    (AffineEtaleReduction.affine (A := k) (NoetherianAffineGroupImage.piece (k := k) s)) :=
  AffineFiniteHopfPiece.group (k := k) B s

def pieceSource (s : Finset B) : G ⟶ AffineEtaleReduction.affine (A := k)
    (NoetherianAffineGroupImage.piece (k := k) s) :=
  f ≫ AffineEtaleReduction.affineMap (NoetherianAffineGroupImage.piece (k := k) s).val
local instance pieceSourceHom (s : Finset B) : IsMonHom (pieceSource f s) := by
  let := AffineFiniteHopfPiece.projection_isMonHom (k := k) B s
  exact CategoryTheory.instIsMonHomComp _ _

theorem pieceSource_coordinates (s : Finset B) :
    NaiveOrthogonal.affineOverHomEquiv (NoetherianAffineGroupImage.piece (k := k) s) G
      (pieceSource f s) = (NoetherianAffineGroupImage.coordinates f).comp
        (NoetherianAffineGroupImage.piece (k := k) s).val :=
  ComponentAffine.coordinates_spec_comp _ B G f (NoetherianAffineGroupImage.piece (k := k) s).val

include hf in
/-- The same old finite Hopf pieces have smooth geometry and faithful flatness. -/
theorem piece_faithfullyFlat (s : Finset B) :
    ((NoetherianAffineGroupImage.coordinates f).comp
      (NoetherianAffineGroupImage.piece (k := k) s).val).toRingHom.FaithfullyFlat := by
  let C := NoetherianAffineGroupImage.piece (k := k) s
  let : GrpObj (AffineEtaleReduction.affine (A := k) C) := AffineFiniteHopfPiece.group (k := k) B s
  let : Algebra.FiniteType k C := AffineFiniteHopfPiece.finiteType (k := k) B s
  have hi : Function.Injective ((NoetherianAffineGroupImage.coordinates f).comp C.val) :=
    hf.comp Subtype.val_injective
  let : _root_.IsReduced C := isReduced_of_injective _ hi
  let : IsAffine (AffineEtaleReduction.affine (A := k) C).left := inferInstanceAs (IsAffine (Spec _))
  let : IsReduced (AffineEtaleReduction.affine (A := k) C).left := inferInstanceAs (IsReduced (Spec _))
  let : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) C).hom :=
    (FaithfulAffineEqualizer.geometry k C inferInstance).2
  let : Smooth (AffineEtaleReduction.affine (A := k) C).hom :=
    AffineReducedField.smooth _
  let : IsMonHom (pieceSource f s) :=
    pieceSourceHom f s
  have h := InjectiveSmoothTargetGroupFlat.coordinates_faithfullyFlat C
    (pieceSource f s) (by
      rw [pieceSource_coordinates]
      exact hi)
  rwa [pieceSource_coordinates] at h

include hf in
/-- Noetherian stabilization keeps the entire old augmentation ideal, including nilpotents. -/
theorem exists_surjective_piece : ∃ s : Finset B,
    Function.Surjective (NoetherianAffineGroupImage.piece (k := k) s).val := by
  let : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) := ComponentAffine.globalFiniteType G
  let : IsNoetherianRing (NaiveOrthogonal.globalRing G) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨s,_,hs⟩ := AugmentationFibre.finite_selection
    (NoetherianAffineGroupImage.coordinates f) (AffineEtaleReduction.counit (A := k) B)
  have hs := hs _ (AffineFiniteHopfPiece.mem_algebra_of_mem_seed (k := k) B s)
  refine ⟨s,AffineKernelRelation.inclusion_surjective
    (pieceSource f s) f
    (NoetherianAffineGroupImage.piece (k := k) s).val
    (NoetherianAffineGroupImage.coordinates f) hf
    (pieceSource_coordinates f s) rfl
    (piece_faithfullyFlat f hf s) ?_⟩
  intro X p hp
  have he : AffineAugmentationKernel.ideal (pieceSource f s) =
      AffineAugmentationKernel.ideal f := by
    unfold AffineAugmentationKernel.ideal AffineAugmentationKernel.coordinates
    rw [pieceSource_coordinates,AffineFiniteHopfPiece.extracted_counit]
    exact hs
  rw [← AffineAugmentationKernel.point_iff f X p,← he,AffineAugmentationKernel.point_iff]
  exact hp

include hf in
/-- The entire target is finite type and the coefficients are FF. -/
theorem finiteType_and_faithfullyFlat : Algebra.FiniteType k B ∧
    (NaiveOrthogonal.affineOverHomEquiv B G f).toRingHom.FaithfullyFlat := by
  obtain ⟨s,hs⟩ := exists_surjective_piece f hf
  let := AffineFiniteHopfPiece.finiteType (k := k) B s
  exact ⟨Algebra.FiniteType.of_surjective _ hs,
    FaithfulAffineEqualizer.of_bijective_intermediate
      (NoetherianAffineGroupImage.piece (k := k) s).val
      (NaiveOrthogonal.affineOverHomEquiv B G f)
      ⟨Subtype.val_injective,hs⟩ (piece_faithfullyFlat f hf s)⟩
end LocalDensityMass.ClosedFieldAffineGroupImage

namespace LocalDensityMass.ClosedFieldInvariantQuotient
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] [Smooth G.hom]
  (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
    (GroupSchemeKernel.pointHom j X).range.Normal)
local instance globalRingReduced : _root_.IsReduced (NaiveOrthogonal.globalRing G) := by
  let := AffineReducedField.global_smooth G
  exact SmoothFieldReduced.reduced (K := k)
local instance quotientAffine : IsAffine (RightInvariantAffine.object j).left :=
  inferInstanceAs (IsAffine (Spec _))

include hN
/-- Right invariants of the normal subgroup are finite type and FF. -/
theorem finiteType_faithfullyFlat :
    Algebra.FiniteType k (RightInvariantAffine.invariants j) ∧
      (RightInvariantAffine.invariants j).val.toRingHom.FaithfullyFlat := by
  let : GrpObj (AffineEtaleReduction.affine (A := k) (RightInvariantAffine.invariants j)) :=
    RightInvariantAffine.group j hN
  let : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  let : IsMonHom (RightInvariantAffine.projection j) := RightInvariantAffine.projection_isMonHom j hN
  have h := @ClosedFieldAffineGroupImage.finiteType_and_faithfullyFlat
    k inferInstance inferInstance G inferInstance inferInstance inferInstance inferInstance
    (RightInvariantAffine.invariants j) inferInstance inferInstance
    (RightInvariantAffine.group j hN) (RightInvariantAffine.projection j)
    (RightInvariantAffine.projection_isMonHom j hN) (by
      rw [RightInvariantAffine.projection_coordinates]
      exact Subtype.val_injective)
  simpa only [RightInvariantAffine.projection_coordinates] using h

/-- The same regular group projection is actually flat and scheme-surjective. -/
theorem flat_surjective : Flat (RightInvariantAffine.projection j).left ∧
    Surjective (RightInvariantAffine.projection j).left := by
  apply FaithfulAffineEqualizer.flat_surjective_of_faithfullyFlat
  rw [RightInvariantAffine.projection_coordinates]
  exact (finiteType_faithfullyFlat j hN).2

/-- Smoothness belongs to the quotient structure map; no smoothness of its kernel is used. -/
theorem smooth : Smooth (RightInvariantAffine.object j).hom := by
  let : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  let : Algebra.FiniteType k (RightInvariantAffine.invariants j) := (finiteType_faithfullyFlat j hN).1
  let : LocallyOfFiniteType (RightInvariantAffine.object j).hom :=
    (FaithfulAffineEqualizer.geometry k (RightInvariantAffine.invariants j) inferInstance).2
  let : _root_.IsReduced (RightInvariantAffine.invariants j) :=
    isReduced_of_injective (RightInvariantAffine.invariants j).val Subtype.val_injective
  let : IsReduced (RightInvariantAffine.object j).left := inferInstanceAs (IsReduced (Spec _))
  exact AffineReducedField.smooth _
end LocalDensityMass.ClosedFieldInvariantQuotient

namespace LocalDensityMass.TriangularLeadingInvariantQuotient
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance invariantQuotientLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance invariantQuotientLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance invariantQuotientLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance invariantQuotientLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance invariantQuotientLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance invariantQuotientLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance invariantQuotientLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance invariantQuotientLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance invariantQuotientLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance invariantQuotientLeadingScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance invariantQuotientLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance invariantQuotientLeadingGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance invariantQuotientIntersectionStageGroup : GrpObj (J).object := (J).group
local instance invariantQuotientIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance invariantQuotientIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance invariantQuotientIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs


/-- The ambient inclusion, with its kernel and depth parents. -/
def inclusion : (J).object ⟶ G := (J).inclusion ≫
  (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q)
local instance ambientInclusionHom : IsMonHom (inclusion q f d cs) :=
  CategoryTheory.instIsMonHomComp _ _

include ht hf in
/-- The old ambient-normal theorem is instantiated internally for this exact composite. -/
theorem normal (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom (inclusion q f d cs) X).range.Normal :=
  TriangularLeadingIntersection.ambient_normal q b c ρ ht f hf d cs X

/-- The faithful projection kills this entire whole stage. -/
theorem killed : inclusion q f d cs ≫ q = 1 := by
  simp only [inclusion,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]

variable [IsAffine G.left]
local instance invariantQuotientKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion (k := k) q).left :=
  GroupSchemeKernel.inclusion_closed q
local instance invariantQuotientPreimageClosed : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance invariantQuotientAmbientClosed : IsClosedImmersion (inclusion q f d cs).left := by
  dsimp only [inclusion,Over.comp_left]
  infer_instance
local instance invariantQuotientStageAffine : IsAffine (J).object.left :=
  isAffine_of_isAffineHom (inclusion q f d cs).left
local instance invariantQuotientTargetAffine : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Constructed output for the same right invariants and projection.
The factor targets the same faithful diagonal image. Kernel equality with J is not asserted. -/
def Geometry : Prop :=
  let j := inclusion q f d cs
  let hnormal := normal q b c ρ ht f hf d cs
  let := RightInvariantAffine.group j hnormal
  Algebra.FiniteType k (RightInvariantAffine.invariants j) ∧
  (RightInvariantAffine.invariants j).val.toRingHom.FaithfullyFlat ∧
  Flat (RightInvariantAffine.projection j).left ∧
  Surjective (RightInvariantAffine.projection j).left ∧
  Smooth (RightInvariantAffine.object j).hom ∧
  IsMonHom (RightInvariantAffine.projection j) ∧
  j ≫ RightInvariantAffine.projection j = 1 ∧
  (∃! qbar : RightInvariantAffine.object j ⟶ AffineEtaleReduction.affine (A := k) B,
    IsMonHom qbar ∧ RightInvariantAffine.projection j ≫ qbar = q)

/-- Geometry and ambient normality supply every quotient output internally. -/
theorem geometry [IsAlgClosed k] [Smooth G.hom] :
    Geometry q b c ρ ht f hf d cs := by
  let j := inclusion q f d cs
  let hnormal := normal q b c ρ ht f hf d cs
  let := RightInvariantAffine.group j hnormal
  obtain ⟨hft,hff⟩ := ClosedFieldInvariantQuotient.finiteType_faithfullyFlat j hnormal
  obtain ⟨hflat,hsurj⟩ := ClosedFieldInvariantQuotient.flat_surjective j hnormal
  exact ⟨hft,hff,hflat,hsurj,ClosedFieldInvariantQuotient.smooth j hnormal,
    RightInvariantAffine.projection_isMonHom j hnormal,
    AffineNormalCokernel.kills j hnormal,
    AffineNormalCokernel.universal j hnormal _ q (killed q f d cs)⟩
end LocalDensityMass.TriangularLeadingInvariantQuotient
