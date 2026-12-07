import LocalDensityMass.Foundations.Unipotence.TriangularLeadingRestrictedQuotient
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.TriangularLeadingQuotientExtension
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

local instance kernelMono : Mono (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_mono q
local notation "U" => GroupSchemeKernel.object q
local notation "jU" => WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingIntersection.stage f d cs) ≫ Unitriangular.Preimage.inclusion (k := k) f d

include ht hf in
/-- Every factor of the same invariant projection has coefficient
injection and faithful flatness. Only the old ambient projection is a cover input. -/
theorem factor_geometry [Flat q.left] [Surjective q.left]
    (qbar : RightInvariantAffine.object jStage ⟶ AffineEtaleReduction.affine (A := k) B)
    (hqbar : letI := RightInvariantAffine.group jStage hNormal; IsMonHom qbar)
    (he : p ≫ qbar = q) :
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv B (RightInvariantAffine.object jStage) qbar) ∧
    Algebra.FiniteType k B ∧
    (NaiveOrthogonal.affineOverHomEquiv B (RightInvariantAffine.object jStage) qbar).toRingHom.FaithfullyFlat ∧
    Flat qbar.left ∧ Surjective qbar.left ∧ LocallyOfFinitePresentation qbar.left := by
  letI := RightInvariantAffine.group jStage hNormal
  letI := hqbar
  letI : IsAffine (RightInvariantAffine.object jStage).left :=
    inferInstanceAs (IsAffine (Spec _))
  letI : Smooth (RightInvariantAffine.object jStage).hom :=
    ClosedFieldInvariantQuotient.smooth jStage hNormal
  letI : Algebra.Smooth k (NaiveOrthogonal.globalRing (RightInvariantAffine.object jStage)) :=
    AffineReducedField.global_smooth (RightInvariantAffine.object jStage)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing (RightInvariantAffine.object jStage)) :=
    SmoothFieldReduced.reduced (K := k)
  have hiq : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G q) :=
    (InjectiveFieldCoordinates.faithfullyFlat q inferInstance inferInstance).injective
  have hi : Function.Injective
      (NaiveOrthogonal.affineOverHomEquiv B (RightInvariantAffine.object jStage) qbar) := by
    intro x y hxy
    apply hiq
    have hc := NaiveOrthogonal.affineOverHomEquiv_comp B p qbar
    rw [he] at hc
    rw [hc]
    exact congrArg (NaiveOrthogonal.globalPullback p) hxy
  obtain ⟨hft,hff⟩ := ClosedFieldAffineGroupImage.finiteType_and_faithfullyFlat qbar hi
  obtain ⟨hflat,hsurj⟩ := FaithfulAffineEqualizer.flat_surjective_of_faithfullyFlat qbar hff
  letI := hft
  letI : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
    inferInstanceAs (IsAffine (Spec _))
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) B).hom :=
    (FaithfulAffineEqualizer.geometry k B hft).2
  exact ⟨hi,hft,hff,hflat,hsurj,AffineGroupFlatNeighborhood.map_finitePresentation qbar⟩

/-- The restricted regular quotient remains a conjunct. Its unique same
qbar also has coefficient faithful flatness and fppf geometry. -/
def Extension : Prop :=
  TriangularLeadingRestrictedQuotient.Quotient (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) ∧
  letI := RightInvariantAffine.group jStage hNormal
  ∃ qbar : RightInvariantAffine.object jStage ⟶ AffineEtaleReduction.affine (A := k) B,
    IsMonHom qbar ∧ p ≫ qbar = q ∧
    (∀ qbar', IsMonHom qbar' → p ≫ qbar' = q → qbar' = qbar) ∧
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv B (RightInvariantAffine.object jStage) qbar) ∧
    Algebra.FiniteType k B ∧
    (NaiveOrthogonal.affineOverHomEquiv B (RightInvariantAffine.object jStage) qbar).toRingHom.FaithfullyFlat ∧
    Flat qbar.left ∧ Surjective qbar.left ∧ LocallyOfFinitePresentation qbar.left

include ht hf in
/-- The cover and smooth quotient supply the extension internally.
No coefficient, reducedness, finite-type or section certificate is requested. -/
theorem extension [IsClosedImmersion f.left] [Flat q.left] [Surjective q.left] :
    Extension (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) := by
  refine ⟨TriangularLeadingRestrictedQuotient.quotient (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf), ?_⟩
  letI := RightInvariantAffine.group jStage hNormal
  obtain ⟨_,_,_,_,_,_,_,qbar,⟨hqbar,he⟩,hu⟩ :=
    TriangularLeadingInvariantQuotient.geometry q b c ρ ht f hf d cs
  exact ⟨qbar,hqbar,he,(fun qb hqb hqbEq => hu qb ⟨hqb,hqbEq⟩),
    factor_geometry (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) qbar hqbar he⟩

end LocalDensityMass.TriangularLeadingQuotientExtension
