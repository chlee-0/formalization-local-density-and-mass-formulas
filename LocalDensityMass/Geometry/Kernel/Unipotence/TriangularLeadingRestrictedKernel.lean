import LocalDensityMass.Geometry.Kernel.SchemeKernel.TauCetiLeadingStageExactKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelFactorPullback
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentInvariantKernel

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TriangularLeadingRestrictedKernel
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance kernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance kernelHom : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
local instance kernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left := GroupSchemeKernel.inclusion_closed q
variable {N : ℕ}
local instance utGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
variable (d : ℕ)
local instance depthGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance depthHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance depthClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance depthMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance preimageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance preimageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance preimageClosed : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance intersectionGroup : GrpObj (J).object := (J).group
local instance intersectionHom : IsMonHom (J).inclusion := (J).isMonHom
local instance intersectionClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local notation "jStage" => TriangularLeadingInvariantQuotient.inclusion q f d cs
local instance ambientHom : IsMonHom jStage := CategoryTheory.instIsMonHomComp _ _
local instance ambientClosed : IsClosedImmersion (jStage).left := by
  dsimp only [TriangularLeadingInvariantQuotient.inclusion, Over.comp_left]
  infer_instance
local instance stageAffine : IsAffine (J).object.left := isAffine_of_isAffineHom (jStage).left

variable {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Module.Basis (Fin n) k V) (c : Module.Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
      (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))


local notation "hNormal" => TriangularLeadingInvariantQuotient.normal q b c ρ ht f hf d cs
local notation "p" => RightInvariantAffine.projection jStage

/-- The factor of the same old invariant projection has a whole flat,
surjective restricted cover. Both whole-kernel inclusion equations remain.
This output does not assert LFP or a regular quotient universal property. -/
def Cover : Prop :=
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  letI := GroupSchemeKernel.groupObject p
  ∃ qbar : RightInvariantAffine.object jStage ⟶ AffineEtaleReduction.affine (A := k) B,
  ∃ hqbar : IsMonHom qbar, ∃ he : p ≫ qbar = q,
    (∀ qbar', IsMonHom qbar' → p ≫ qbar' = q → qbar' = qbar) ∧
    letI := hqbar
    letI := GroupSchemeKernel.groupObject qbar
    let r := GroupKernelFactor.comparison p qbar q he
    letI := GroupKernelFactor.comparison_isMonHom p qbar q he
    letI := GroupSchemeKernel.groupObject r
    IsMonHom r ∧
    r ≫ GroupSchemeKernel.inclusion qbar = GroupSchemeKernel.inclusion q ≫ p ∧
    CategoryTheory.IsPullback (GroupSchemeKernel.inclusion q).left r.left
      (p).left (GroupSchemeKernel.inclusion qbar).left ∧
    Flat r.left ∧ Surjective r.left ∧
    (∃ E : GroupSchemeKernel.object p ≅ GroupSchemeKernel.object r,
      IsMonHom E.hom ∧ IsMonHom E.inv ∧
      (E.hom ≫ GroupSchemeKernel.inclusion r) ≫ GroupSchemeKernel.inclusion q =
        GroupSchemeKernel.inclusion p ∧
      E.inv ≫ GroupSchemeKernel.inclusion p =
        GroupSchemeKernel.inclusion r ≫ GroupSchemeKernel.inclusion q) ∧
    (∃ a : (J).object ≅ GroupSchemeKernel.object r,
      IsMonHom a.hom ∧ IsMonHom a.inv ∧
      (a.hom ≫ GroupSchemeKernel.inclusion r) ≫ GroupSchemeKernel.inclusion q = jStage ∧
      a.inv ≫ jStage = GroupSchemeKernel.inclusion r ≫ GroupSchemeKernel.inclusion q)

include ht hf in
/-- Geometry supplies qbar and the cover; LOCAL9057 supplies the old
stage/kernel Iso. The existing factor pullback transports that entire kernel. -/
theorem cover [IsClosedImmersion f.left] : Cover (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) := by
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  letI := GroupSchemeKernel.groupObject p
  obtain ⟨_,_,hp,hs,_,_,_,qbar,⟨hqbar,he⟩,hu⟩ :=
    TriangularLeadingInvariantQuotient.geometry q b c ρ ht f hf d cs
  letI := hqbar
  letI := GroupSchemeKernel.groupObject qbar
  let r := GroupKernelFactor.comparison p qbar q he
  letI := GroupKernelFactor.comparison_isMonHom p qbar q he
  letI := GroupSchemeKernel.groupObject r
  have hpb := GroupKernelFactor.scheme_isPullback p qbar q he
  let E := GroupKernelFactor.kernelIso p qbar q he
  have hE := GroupKernelFactor.kernelIso_group p qbar q he
  have hEt : (E.hom ≫ GroupSchemeKernel.inclusion r) ≫ GroupSchemeKernel.inclusion q =
      GroupSchemeKernel.inclusion p := by
    change (GroupKernelFactor.oldToKernel p qbar q he ≫ GroupSchemeKernel.inclusion r) ≫
      GroupSchemeKernel.inclusion q = GroupSchemeKernel.inclusion p
    rw [GroupKernelFactor.oldToKernel_triangle,GroupKernelFactor.oldToSource_triangle]
  have hEi : E.inv ≫ GroupSchemeKernel.inclusion p =
      GroupSchemeKernel.inclusion r ≫ GroupSchemeKernel.inclusion q :=
    GroupKernelFactor.kernelToOld_triangle p qbar q he
  obtain ⟨_,_,hIso,_,_⟩ :=
    TriangularLeadingInvariantKernel.exact q b c ρ ht f hf d cs
  change ∃ a : (J).object ≅ GroupSchemeKernel.object p,
    IsMonHom a.hom ∧ IsMonHom a.inv ∧
    a.hom ≫ GroupSchemeKernel.inclusion p = jStage ∧
    a.inv ≫ jStage = GroupSchemeKernel.inclusion p at hIso
  obtain ⟨a,ha,hai,hat,hait⟩ := hIso
  letI := ha
  letI := hai
  letI := hE.1
  letI := hE.2
  refine ⟨qbar,hqbar,he,(fun qb hqb hqbEq => hu qb ⟨hqb,hqbEq⟩),
    GroupKernelFactor.comparison_isMonHom p qbar q he,
    GroupKernelFactor.comparison_triangle p qbar q he,hpb,
    MorphismProperty.of_isPullback (P := @Flat) hpb hp,
    MorphismProperty.of_isPullback (P := @Surjective) hpb hs,
    ⟨E,hE.1,hE.2,hEt,hEi⟩,a ≪≫ E,
    CategoryTheory.instIsMonHomComp _ _,CategoryTheory.instIsMonHomComp _ _,?_,?_⟩
  · change ((a.hom ≫ E.hom) ≫ GroupSchemeKernel.inclusion r) ≫
      GroupSchemeKernel.inclusion q = jStage
    calc
      _ = a.hom ≫ ((E.hom ≫ GroupSchemeKernel.inclusion r) ≫ GroupSchemeKernel.inclusion q) := by
        simp only [Category.assoc]
      _ = a.hom ≫ GroupSchemeKernel.inclusion p := by rw [hEt]
      _ = jStage := hat
  · change (E.inv ≫ a.inv) ≫ jStage = _
    rw [Category.assoc,hait,hEi]

include ht hf in
/-- Existing finite-presentation geometry applies to the same projection. -/
theorem projection_finitePresentation : LocallyOfFinitePresentation (p).left := by
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  letI := GroupSchemeKernel.groupObject p
  letI : Smooth (RightInvariantAffine.object jStage).hom :=
    ClosedFieldInvariantQuotient.smooth jStage hNormal
  letI : IsAffine (RightInvariantAffine.object jStage).left :=
    inferInstanceAs (IsAffine (Spec _))
  exact AffineGroupFlatNeighborhood.map_finitePresentation p

include ht hf in
/-- Every factor inherits LFP by the pullback.
Together with Cover this supplies fppf geometry, without a subgroup geometry premise. -/
theorem restricted_finitePresentation
    (qbar : RightInvariantAffine.object jStage ⟶ AffineEtaleReduction.affine (A := k) B)
    (hqbar : letI := RightInvariantAffine.group jStage hNormal; IsMonHom qbar)
    (he : p ≫ qbar = q) :
    letI := RightInvariantAffine.group jStage hNormal
    letI := hqbar
    LocallyOfFinitePresentation (GroupKernelFactor.comparison p qbar q he).left := by
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  letI := GroupSchemeKernel.groupObject p
  letI := hqbar
  exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (GroupKernelFactor.scheme_isPullback p qbar q he)
    (projection_finitePresentation (q := q) (f := f) (d := d) (cs := cs)
      (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf))

end LocalDensityMass.TriangularLeadingRestrictedKernel
