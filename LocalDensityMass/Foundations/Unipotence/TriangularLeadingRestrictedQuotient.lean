import LocalDensityMass.Geometry.Kernel.Unipotence.TriangularLeadingRestrictedKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.TriangularLeadingRestrictedQuotient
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

/-- The same restricted N action has its whole kernel pair and regular
invariant-map quotient into every Scheme. No point lift or section is supplied. -/
def Quotient : Prop :=
  TriangularLeadingRestrictedKernel.Cover (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) ∧
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  ∃ qbar : RightInvariantAffine.object jStage ⟶ AffineEtaleReduction.affine (A := k) B,
  ∃ hqbar : IsMonHom qbar, ∃ he : p ≫ qbar = q,
    letI := hqbar
    letI := GroupSchemeKernel.groupObject qbar
    let r := GroupKernelFactor.comparison p qbar q he
    letI := GroupKernelFactor.comparison_isMonHom p qbar q he
    letI := GroupSchemeKernel.groupObject r
    (∀ qbar', IsMonHom qbar' → p ≫ qbar' = q → qbar' = qbar) ∧
    IsMonHom r ∧
    IsPullback (GroupSchemeKernel.inclusion q).left r.left
      (p).left (GroupSchemeKernel.inclusion qbar).left ∧
    Flat r.left ∧ Surjective r.left ∧ LocallyOfFinitePresentation r.left ∧
    (∃ a : (J).object ≅ GroupSchemeKernel.object r,
      IsMonHom a.hom ∧ IsMonHom a.inv ∧
      a.hom ≫ GroupSchemeKernel.inclusion r = jU ∧
      a.inv ≫ jU = GroupSchemeKernel.inclusion r) ∧
    RightInvariantAffine.action jU ≫ r = fst U (J).object ≫ r ∧
    (∃ t : U ⊗ (J).object ≅ pullback r r,
      t.hom ≫ pullback.fst r r = fst U (J).object ∧
      t.hom ≫ pullback.snd r r = RightInvariantAffine.action jU) ∧
    (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (m : U ⟶ Z),
      RightInvariantAffine.action jU ≫ m = fst U (J).object ≫ m →
      ∃! b : GroupSchemeKernel.object qbar ⟶ Z, r ≫ b = m)

include ht hf in
/-- The cover and whole kernel Iso supply all quotient outputs
internally. Descent is along the flat surjection, including nonreduced tests. -/
theorem quotient [IsClosedImmersion f.left] : Quotient (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) := by
  let j : (J).object ⟶ U := jU
  have hj : j ≫ GroupSchemeKernel.inclusion q = jStage := by
    change ((J).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) ≫
      GroupSchemeKernel.inclusion q = _
    exact Category.assoc _ _ _
  have hCover := TriangularLeadingRestrictedKernel.cover
    (q := q) (f := f) (d := d) (cs := cs)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
  refine ⟨hCover,?_⟩
  letI := RightInvariantAffine.group jStage hNormal
  letI := RightInvariantAffine.projection_isMonHom jStage hNormal
  letI := GroupSchemeKernel.groupObject p
  obtain ⟨qbar,hqbar,he,hu,hr,htriangle,hpb,hflat,hsurj,hE,a,ha,hai,hat,hait⟩ := hCover
  letI := hqbar
  letI := GroupSchemeKernel.groupObject qbar
  let r := GroupKernelFactor.comparison p qbar q he
  letI := GroupKernelFactor.comparison_isMonHom p qbar q he
  letI := GroupSchemeKernel.groupObject r
  letI := ha
  letI := hai
  have hatU : a.hom ≫ GroupSchemeKernel.inclusion r = j := by
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    exact hat.trans hj.symm
  have haitU : a.inv ≫ j = GroupSchemeKernel.inclusion r := by
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    calc
      (a.inv ≫ j) ≫ GroupSchemeKernel.inclusion q =
        a.inv ≫ (j ≫ GroupSchemeKernel.inclusion q) := Category.assoc _ _ _
      _ = a.inv ≫ jStage := congrArg (fun z => a.inv ≫ z) hj
      _ = GroupSchemeKernel.inclusion r ≫ GroupSchemeKernel.inclusion q := hait
  have hkill : j ≫ r = 1 := by
    rw [← hatU,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  have hInvariant : RightInvariantAffine.action j ≫ r = fst U (J).object ≫ r := by
    simp only [RightInvariantAffine.action,MonObj.mul_comp,Category.assoc,hkill,
      MonObj.comp_one,mul_one]
  let t : U ⊗ (J).object ≅ pullback r r :=
    tensorIso (Iso.refl U) a ≪≫ GroupKernelPair.iso r
  have ht1 : t.hom ≫ pullback.fst r r = fst U (J).object := by
    change ((𝟙 U ⊗ₘ a.hom) ≫ GroupKernelPair.toPair r) ≫ pullback.fst r r = _
    rw [Category.assoc,GroupKernelPair.toPair_fst,tensorHom_fst,Category.comp_id]
  have ht2 : t.hom ≫ pullback.snd r r = RightInvariantAffine.action j := by
    change ((𝟙 U ⊗ₘ a.hom) ≫ GroupKernelPair.toPair r) ≫ pullback.snd r r = _
    rw [Category.assoc,GroupKernelPair.toPair_snd,MonObj.comp_mul,tensorHom_fst,Category.comp_id]
    change fst U (J).object * ((𝟙 U ⊗ₘ a.hom) ≫
      (snd U (GroupSchemeKernel.object r) ≫ GroupSchemeKernel.inclusion r)) = _
    rw [← Category.assoc,tensorHom_snd,Category.assoc,hatU]
    rfl
  refine ⟨qbar,hqbar,he,hu,hr,hpb,hflat,hsurj,
    TriangularLeadingRestrictedKernel.restricted_finitePresentation
      (q := q) (f := f) (d := d) (cs := cs)
      (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) qbar hqbar he,
    ⟨a,ha,hai,hatU,haitU⟩,hInvariant,⟨t,ht1,ht2⟩,?_⟩
  intro Z m hm
  change RightInvariantAffine.action j ≫ m = fst U (J).object ≫ m at hm
  letI := hflat
  letI := hsurj
  letI : IsAffine (U).left := (GroupSchemeKernel.geometry q).1
  letI : IsAffine (GroupSchemeKernel.object qbar).left := by
    letI : IsAffine (RightInvariantAffine.object jStage).left := inferInstanceAs (IsAffine (Spec _))
    letI := GroupSchemeKernel.inclusion_closed qbar
    exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion qbar).left
  letI : IsAffineHom r.left := inferInstance
  apply AffineCoverMorphismDescent.exists_unique_factor r m
  intro X x y hxy
  obtain ⟨v,hv,_⟩ := GroupKernelPair.unique_difference r X x y hxy
  let n := v ≫ a.inv
  have hn : n ≫ j = v ≫ GroupSchemeKernel.inclusion r := by
    dsimp only [n]
    rw [Category.assoc,haitU]
  have hxyN : x * (n ≫ j) = y := by rw [hn]; exact hv
  have heq := congrArg (fun z => lift x n ≫ z) hm
  have hsame : (x * (n ≫ j)) ≫ m = x ≫ m := by
    simpa only [RightInvariantAffine.action,← Category.assoc,MonObj.comp_mul,lift_fst,lift_snd]
      using heq
  rw [hxyN] at hsame
  exact hsame.symm

end LocalDensityMass.TriangularLeadingRestrictedQuotient
