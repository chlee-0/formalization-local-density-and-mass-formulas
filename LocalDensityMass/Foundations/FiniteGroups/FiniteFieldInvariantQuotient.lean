import LocalDensityMass.Foundations.AffineGeometry.Morphisms.NoetherianAffineGroupImage
import LocalDensityMass.Geometry.Kernel.Unipotence.AffineUnipotentIso
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Geometry.Kernel.IdentityComponent.GroupKernelGlobalDimension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroup
import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction

/-! Geometry of the normal invariant quotient of an arbitrary smooth
affine group over a finite field. Finite type and faithful flatness are derived
from the inclusion of invariants. No lattice model, quotient geometry,
whole-kernel identification or torsor certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFieldInvariantQuotient
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] [Smooth G.hom]
  (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
    (GroupSchemeKernel.pointHom j X).range.Normal)

local instance groupLocallyOfFiniteType : LocallyOfFiniteType G.hom := inferInstance
local instance globalRingReduced : _root_.IsReduced (NaiveOrthogonal.globalRing G) := by
  letI := AffineReducedField.global_smooth G
  exact SmoothFieldReduced.reduced (K := k)
local instance quotientAffine : IsAffine (RightInvariantAffine.object j).left :=
  inferInstanceAs (IsAffine (Spec _))

include hN

/-- Entire invariant algebra is finite type and its inclusion is
faithfully flat, without target finiteness or flatness as a premise. -/
theorem finiteType_faithfullyFlat :
    Algebra.FiniteType k (RightInvariantAffine.invariants j) ∧
      (RightInvariantAffine.invariants j).val.toRingHom.FaithfullyFlat := by
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (RightInvariantAffine.invariants j)) :=
    RightInvariantAffine.group j hN
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  have h := @NoetherianAffineGroupImage.finiteType_and_faithfullyFlat
    k inferInstance inferInstance G inferInstance inferInstance inferInstance inferInstance
    (RightInvariantAffine.invariants j) inferInstance inferInstance
    (RightInvariantAffine.group j hN) (RightInvariantAffine.projection j)
    (RightInvariantAffine.projection_isMonHom j hN) (by
      rw [RightInvariantAffine.projection_coordinates]
      exact Subtype.val_injective)
  simpa only [NoetherianAffineGroupImage.coordinates,
    RightInvariantAffine.projection_coordinates] using h

theorem flat_surjective :
    Flat (RightInvariantAffine.projection j).left ∧
      Surjective (RightInvariantAffine.projection j).left := by
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  apply FaithfulAffineEqualizer.flat_surjective_of_faithfullyFlat
  rw [RightInvariantAffine.projection_coordinates]
  exact (finiteType_faithfullyFlat j hN).2

/-- Reducedness is reflected by the invariant inclusion. Smoothness is
asserted for the target structure map, not the projection or its whole kernel. -/
theorem smooth : Smooth (RightInvariantAffine.object j).hom := by
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (RightInvariantAffine.invariants j)) :=
    RightInvariantAffine.group j hN
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  have hr : _root_.IsReduced (RightInvariantAffine.invariants j) :=
    isReduced_of_injective (RightInvariantAffine.invariants j).val Subtype.val_injective
  exact FaithfulAffineEqualizer.smooth k (RightInvariantAffine.invariants j)
    (finiteType_faithfullyFlat j hN).1 hr

theorem connected [ConnectedSpace G.left] :
    ConnectedSpace (RightInvariantAffine.object j).left :=
  (flat_surjective j hN).2.1.connectedSpace
    (RightInvariantAffine.projection j).left.continuous

/-- Connectedness of a scalar source is carried through the base-changed projection. No geometric connectedness of the target is assumed. -/
theorem connected_pullback {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := k))
    [ConnectedSpace ((Over.pullback b).obj G).left] :
    ConnectedSpace ((Over.pullback b).obj (RightInvariantAffine.object j)).left := by
  let q := (Over.pullback b).map (RightInvariantAffine.projection j)
  have hs : Surjective q.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) _ _ (flat_surjective j hN).2
  exact hs.1.connectedSpace q.left.continuous

/-- Universal rational scheme unipotence descends through the injective
coordinate map. No representation, flag or quotient-unipotence certificate. -/
theorem unipotent (hG : SchemeLinear.IsUnipotent G) :
    letI := RightInvariantAffine.group j hN
    SchemeLinear.IsUnipotent (RightInvariantAffine.object j) := by
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  let R := NaiveOrthogonal.globalRing G
  let B := RightInvariantAffine.invariants j
  letI : GrpObj (AffineEtaleReduction.affine (A := k) R) := AffineFieldFlat.coordinateGroup G
  letI : IsAffine (AffineEtaleReduction.affine (A := k) R).left := inferInstanceAs (IsAffine (Spec _))
  let e := ComponentAffine.globalIso G
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  have hR : SchemeLinear.IsUnipotent (AffineEtaleReduction.affine (A := k) R) :=
    SchemeLinear.unipotent_of_group_iso e hG
  let q := RightInvariantAffine.projection j
  let θ : B →ₐ[k] R := B.val
  have he : q = e.hom ≫ AffineEtaleReduction.affineMap θ :=
    (AffineAugmentationKernel.expression q).trans
      (congrArg (fun z : B →ₐ[k] R => e.hom ≫ AffineEtaleReduction.affineMap z)
        (RightInvariantAffine.projection_coordinates j))
  have hi : e.inv ≫ q = AffineEtaleReduction.affineMap θ :=
    (congrArg (fun z : G ⟶ RightInvariantAffine.object j => e.inv ≫ z) he).trans
      (e.inv_hom_id_assoc (AffineEtaleReduction.affineMap θ))
  have hc : IsMonHom (e.inv ≫ q) := CategoryTheory.instIsMonHomComp e.inv q
  letI : GrpObj (AffineEtaleReduction.affine (A := k) B) := RightInvariantAffine.group j hN
  have hn : IsMonHom (AffineEtaleReduction.affineMap θ) := hi ▸ hc
  exact @SchemeLinear.unipotent_of_coordinates_injective k inferInstance
    R inferInstance inferInstance (AffineFieldFlat.coordinateGroup G)
    B inferInstance inferInstance (RightInvariantAffine.group j hN)
    (AffineEtaleReduction.affineMap θ) hn (by
      rw [AffineEtaleReduction.coordinates_affineMap]
      exact Subtype.val_injective) hR

theorem finitePresentation :
    LocallyOfFinitePresentation (RightInvariantAffine.projection j).left := by
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  letI : LocallyOfFiniteType (RightInvariantAffine.object j).hom :=
    (FaithfulAffineEqualizer.geometry k (RightInvariantAffine.invariants j)
      (finiteType_faithfullyFlat j hN).1).2
  exact AffineGroupFlatNeighborhood.map_finitePresentation _

/-- Pullback covers and lifts, preserving arbitrary nonreduced tests.
This does not assert surjectivity on every set of global scheme points. -/
theorem fppf_local_lifts
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ RightInvariantAffine.object j) :
    ∃ T : Over (NaiveOrthogonal.Base (A := k)), ∃ c : T ⟶ X,
    ∃ g : T ⟶ G, Flat c.left ∧ Surjective c.left ∧
      LocallyOfFinitePresentation c.left ∧
      g ≫ RightInvariantAffine.projection j = c ≫ q := by
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  obtain ⟨hf,hs⟩ := flat_surjective j hN
  have hp := finitePresentation j hN
  exact ⟨GroupKernelPair.cover _ q,GroupKernelPair.coverMap _ q,GroupKernelPair.coverLift _ q,
    (GroupKernelPair.cover_fppf _ q hf hs hp).1,(GroupKernelPair.cover_fppf _ q hf hs hp).2.1,
      (GroupKernelPair.cover_fppf _ q hf hs hp).2.2,GroupKernelPair.cover_triangle _ q⟩

/-- The entire possibly nonreduced kernel, before any Ga identification. -/
theorem dimension_add :
    letI := RightInvariantAffine.group j hN
    topologicalKrullDim G.left =
      topologicalKrullDim (RightInvariantAffine.object j).left +
        topologicalKrullDim (GroupSchemeKernel.object (RightInvariantAffine.projection j)).left := by
  letI : GrpObj (RightInvariantAffine.object j) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) :=
    RightInvariantAffine.projection_isMonHom j hN
  letI : LocallyOfFiniteType (RightInvariantAffine.object j).hom :=
    (FaithfulAffineEqualizer.geometry k (RightInvariantAffine.invariants j)
      (finiteType_faithfullyFlat j hN).1).2
  exact GroupSchemeKernel.dimension_add _ (flat_surjective j hN).1

end LocalDensityMass.FiniteFieldInvariantQuotient
