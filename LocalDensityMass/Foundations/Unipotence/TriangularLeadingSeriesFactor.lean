import LocalDensityMass.Foundations.Unipotence.TriangularLeadingQuotientSeries
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelDomainIso
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentInvariantKernel

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.TriangularLeadingSeriesFactor
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]
local instance kernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance kernelHom : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
local instance kernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left := GroupSchemeKernel.inclusion_closed q
variable {N : ℕ}
local instance gaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance utGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
variable {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))
include ht hf in
/-- The old whole-unipotent kernel Iso on each same supplied node. -/
theorem node_kernel [IsClosedImmersion f.left] (r : ℕ)
    (v : Fin (Unitriangular.Preimage.LeadingGlobal.series f r).length) :
  let J := Unitriangular.Preimage.LeadingGlobal.node f r v
  letI := J.group
  letI := J.isMonHom
  letI := J.closed
  let j := J.inclusion ≫ GroupSchemeKernel.inclusion q
  let hn := TriangularLeadingGlobal.node_normal q b c ρ ht f hf r v
  letI : IsMonHom j := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion j.left := by
    change IsClosedImmersion (J.inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine J.object.left := isAffine_of_isAffineHom j.left
  letI := RightInvariantAffine.group j hn
  letI := RightInvariantAffine.projection_isMonHom j hn
  letI := GroupSchemeKernel.groupObject (RightInvariantAffine.projection j)
  ∃ E : J.object ≅ GroupSchemeKernel.object (RightInvariantAffine.projection j),
    IsMonHom E.hom ∧ IsMonHom E.inv ∧
    E.hom ≫ GroupSchemeKernel.inclusion (RightInvariantAffine.projection j) = j ∧
    E.inv ≫ j = GroupSchemeKernel.inclusion (RightInvariantAffine.projection j) := by
  let J := Unitriangular.Preimage.LeadingGlobal.node f r v
  letI := J.group
  letI := J.isMonHom
  letI := J.closed
  let j := J.inclusion ≫ GroupSchemeKernel.inclusion q
  let hn := TriangularLeadingGlobal.node_normal q b c ρ ht f hf r v
  letI : IsMonHom j := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion j.left := by
    change IsClosedImmersion (J.inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine J.object.left := isAffine_of_isAffineHom j.left
  letI := RightInvariantAffine.group j hn
  letI := RightInvariantAffine.projection_isMonHom j hn
  letI := GroupSchemeKernel.groupObject (RightInvariantAffine.projection j)
  let z : J.object ⟶ Unitriangular.object k N := J.inclusion ≫ f
  letI : IsMonHom z := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion z.left := by
    change IsClosedImmersion (J.inclusion.left ≫ f.left)
    infer_instance
  have hU := UnitriangularWeighted.unipotent_closed_factor N J.object z
  let E := UnipotentInvariantKernel.kernelIso j hn hU
  have hE := UnipotentInvariantKernel.kernelIso_group j hn hU
  exact ⟨E,hE.1,hE.2,UnipotentInvariantKernel.toKernel_triangle j hn,
    UnipotentInvariantKernel.fromKernel_triangle j hn hU⟩

variable (r i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f r).length)
local notation "J0" => Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "J1" => Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i+1) hi)
local notation "j0" => WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))) ≫ GroupSchemeKernel.inclusion q
local notation "j1" => WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i+1) hi)) ≫ GroupSchemeKernel.inclusion q
local notation "hn0" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "hn1" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (i+1) hi)
local notation "Q0" => RightInvariantAffine.object j0
local notation "Q1" => RightInvariantAffine.object j1
local notation "p0" => RightInvariantAffine.projection j0
local notation "p1" => RightInvariantAffine.projection j1
local notation "step" => Unitriangular.Preimage.LeadingGlobal.arrow f r i hi

/-- A supplied-stage factor cover, with its whole kernel.
Closed Ga factor embeddings, a shorter tail and a section are not asserted. -/
def Factor : Prop :=
  TriangularLeadingQuotientSeries.Successor (q := q) (f := f) (b := b) (c := c)
    (ρ := ρ) (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi) ∧
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  letI := RightInvariantAffine.projection_isMonHom j0 hn0
  letI := RightInvariantAffine.projection_isMonHom j1 hn1
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  ∃ a : Q0 ⟶ Q1, ∃ ha : IsMonHom a, ∃ he : p0 ≫ a = p1,
    letI := ha
    letI := GroupSchemeKernel.groupObject a
    ∃ t : (J1).object ⟶ GroupSchemeKernel.object a, ∃ htgroup : IsMonHom t,
      t ≫ GroupSchemeKernel.inclusion a = j1 ≫ p0 ∧
      IsPullback (j1).left t.left (p0).left (GroupSchemeKernel.inclusion a).left ∧
      Flat t.left ∧ Surjective t.left ∧ LocallyOfFinitePresentation t.left ∧
      letI := htgroup
      letI := GroupSchemeKernel.groupObject t
      ∃ α : (J0).object ≅ GroupSchemeKernel.object t,
        IsMonHom α.hom ∧ IsMonHom α.inv ∧
        α.hom ≫ GroupSchemeKernel.inclusion t = step ∧
        α.inv ≫ step = GroupSchemeKernel.inclusion t

include ht hf in
/-- The old node/kernel Isos transport the p_i pullback to the
same successor. No reducedness or smoothness of any node is used. -/
theorem factor [IsClosedImmersion f.left] : Factor (q := q) (f := f) (b := b) (c := c)
    (ρ := ρ) (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi) := by
  have hOld := TriangularLeadingQuotientSeries.successor (q := q) (f := f)
    (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  refine ⟨hOld,?_⟩
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  letI := RightInvariantAffine.projection_isMonHom j0 hn0
  letI := RightInvariantAffine.projection_isMonHom j1 hn1
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨hs,hclosed,hstep,hAlt,a,ha,he,hunique,hinj,hff,hflat,hsurj,hlfp,hrest⟩ := hOld
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  letI := GroupSchemeKernel.groupObject p0
  letI := GroupSchemeKernel.groupObject p1
  obtain ⟨E0,hE0,hE0i,hE0t,hE0it⟩ := node_kernel q f b c ρ ht hf r
    (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
  obtain ⟨E1,hE1,hE1i,hE1t,hE1it⟩ := node_kernel q f b c ρ ht hf r (Fin.mk (i+1) hi)
  letI := hE0
  letI := hE0i
  letI := hE1
  letI := hE1i
  let s := GroupKernelFactor.comparison p0 a p1 he
  letI := GroupKernelFactor.comparison_isMonHom p0 a p1 he
  let t := E1.hom ≫ s
  letI : IsMonHom t := CategoryTheory.instIsMonHomComp _ _
  letI := GroupSchemeKernel.groupObject s
  letI := GroupSchemeKernel.groupObject t
  have htriangle : t ≫ GroupSchemeKernel.inclusion a = j1 ≫ p0 := by
    change (E1.hom ≫ s) ≫ GroupSchemeKernel.inclusion a = _
    rw [Category.assoc,GroupKernelFactor.comparison_triangle,← Category.assoc,hE1t]
  have hpb : IsPullback j1 t p0 (GroupSchemeKernel.inclusion a) := by
    exact (GroupKernelFactor.isPullback p0 a p1 he).of_iso E1.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by change GroupSchemeKernel.inclusion p1 = E1.inv ≫ j1; exact hE1it.symm)
      (by change s = E1.inv ≫ (E1.hom ≫ s); simp only [Iso.inv_hom_id_assoc])
      (by simp) (by simp)
  have hpbScheme := hpb.map (Over.forget _)
  obtain ⟨hpflat,hpsurj⟩ := ClosedFieldInvariantQuotient.flat_surjective j0 hn0
  letI : Smooth (Q0).hom := ClosedFieldInvariantQuotient.smooth j0 hn0
  have hplfp := AffineGroupFlatNeighborhood.map_finitePresentation p0
  let E := GroupKernelFactor.kernelIso p0 a p1 he
  have hE := GroupKernelFactor.kernelIso_group p0 a p1 he
  letI := hE.1
  letI := hE.2
  let S := GroupKernelSourceIso.iso t s E1 rfl
  have hS := GroupKernelSourceIso.iso_groups t s E1 rfl
  letI := hS.1
  letI := hS.2
  letI : IsMonHom (E ≪≫ S.symm).hom := by
    change IsMonHom (E.hom ≫ S.inv)
    exact CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom (E ≪≫ S.symm).inv := by
    change IsMonHom (S.hom ≫ E.inv)
    exact CategoryTheory.instIsMonHomComp _ _
  let α : (J0).object ≅ GroupSchemeKernel.object t := E0 ≪≫ E ≪≫ S.symm
  have hEinclusion : (E.hom ≫ GroupSchemeKernel.inclusion s) ≫
      GroupSchemeKernel.inclusion p1 = GroupSchemeKernel.inclusion p0 := by
    change (GroupKernelFactor.oldToKernel p0 a p1 he ≫ GroupSchemeKernel.inclusion s) ≫ _ = _
    rw [GroupKernelFactor.oldToKernel_triangle,GroupKernelFactor.oldToSource_triangle]
  have hSinclusion : S.inv ≫ GroupSchemeKernel.inclusion t =
      GroupSchemeKernel.inclusion s ≫ E1.inv := GroupKernelSourceIso.inv_inclusion t s E1 rfl
  have hcomp : ((E.hom ≫ S.inv) ≫ GroupSchemeKernel.inclusion t) ≫ j1 =
      GroupSchemeKernel.inclusion p0 := by
    calc
      _ = E.hom ≫ (S.inv ≫ GroupSchemeKernel.inclusion t) ≫ j1 := by simp only [Category.assoc]
      _ = E.hom ≫ (GroupSchemeKernel.inclusion s ≫ E1.inv) ≫ j1 := by rw [hSinclusion]
      _ = (E.hom ≫ GroupSchemeKernel.inclusion s) ≫ (E1.inv ≫ j1) := by simp only [Category.assoc]
      _ = (E.hom ≫ GroupSchemeKernel.inclusion s) ≫ GroupSchemeKernel.inclusion p1 := by rw [hE1it]
      _ = GroupSchemeKernel.inclusion p0 := hEinclusion
  have hα : α.hom ≫ GroupSchemeKernel.inclusion t = step := by
    letI : Mono j1 := Over.mono_of_mono_left _
    apply (cancel_mono j1).mp
    calc
      _ = E0.hom ≫ (((E.hom ≫ S.inv) ≫ GroupSchemeKernel.inclusion t) ≫ j1) := by
        simp only [α,Iso.trans_hom,Iso.symm_hom,Category.assoc]
      _ = E0.hom ≫ GroupSchemeKernel.inclusion p0 := by rw [hcomp]
      _ = j0 := hE0t
      _ = step ≫ j1 := by rw [← Category.assoc,hstep]
  refine ⟨a,ha,he,t,inferInstance,htriangle,hpbScheme,
    MorphismProperty.of_isPullback (P := @Flat) hpbScheme hpflat,
    MorphismProperty.of_isPullback (P := @Surjective) hpbScheme hpsurj,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpbScheme hplfp,
    α,CategoryTheory.instIsMonHomComp _ _,CategoryTheory.instIsMonHomComp _ _,hα,?_⟩
  rw [← hα,Iso.inv_hom_id_assoc]

/-- The same successor action has its regular quotient into
every target Scheme. This retains, rather than replaces, the factor cover. -/
def Quotient : Prop :=
  Factor (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
    (r := r) (i := i) (hi := hi) ∧
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  letI := RightInvariantAffine.projection_isMonHom j0 hn0
  letI := RightInvariantAffine.projection_isMonHom j1 hn1
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsMonHom step := (Unitriangular.Preimage.LeadingGlobal.arrow_geometry f r i hi).1
  ∃ a : Q0 ⟶ Q1, ∃ ha : IsMonHom a, ∃ he : p0 ≫ a = p1,
    letI := ha
    letI := GroupSchemeKernel.groupObject a
    ∃ t : (J1).object ⟶ GroupSchemeKernel.object a, ∃ htgroup : IsMonHom t,
      t ≫ GroupSchemeKernel.inclusion a = j1 ≫ p0 ∧
      IsPullback (j1).left t.left (p0).left (GroupSchemeKernel.inclusion a).left ∧
      Flat t.left ∧ Surjective t.left ∧ LocallyOfFinitePresentation t.left ∧
      letI := htgroup
      letI := GroupSchemeKernel.groupObject t
      ∃ α : (J0).object ≅ GroupSchemeKernel.object t,
        IsMonHom α.hom ∧ IsMonHom α.inv ∧
        α.hom ≫ GroupSchemeKernel.inclusion t = step ∧
        α.inv ≫ step = GroupSchemeKernel.inclusion t ∧
        RightInvariantAffine.action step ≫ t = fst (J1).object (J0).object ≫ t ∧
        (∃ P : (J1).object ⊗ (J0).object ≅ pullback t t,
          P.hom ≫ pullback.fst t t = fst (J1).object (J0).object ∧
          P.hom ≫ pullback.snd t t = RightInvariantAffine.action step) ∧
        (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (m : (J1).object ⟶ Z),
          RightInvariantAffine.action step ≫ m = fst (J1).object (J0).object ≫ m →
          ∃! z : GroupSchemeKernel.object a ⟶ Z, t ≫ z = m)

include ht hf in
/-- Existing kernel-pair and affine cover descent apply to the supplied
node map. No arbitrary quotient point is lifted and no node is reduced. -/
theorem quotient [IsClosedImmersion f.left] : Quotient (q := q) (f := f) (b := b) (c := c)
    (ρ := ρ) (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi) := by
  have hFactor := factor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
    (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  refine ⟨hFactor,?_⟩
  letI := (J0).group
  letI := (J1).group
  letI := (J0).isMonHom
  letI := (J1).isMonHom
  letI := (J0).closed
  letI := (J1).closed
  letI : IsMonHom j0 := CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom j1 := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j0).left := by
    change IsClosedImmersion ((J0).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsClosedImmersion (j1).left := by
    change IsClosedImmersion ((J1).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (J0).object.left := isAffine_of_isAffineHom (j0).left
  letI : IsAffine (J1).object.left := isAffine_of_isAffineHom (j1).left
  letI := RightInvariantAffine.group j0 hn0
  letI := RightInvariantAffine.group j1 hn1
  letI := RightInvariantAffine.projection_isMonHom j0 hn0
  letI := RightInvariantAffine.projection_isMonHom j1 hn1
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsMonHom step := (Unitriangular.Preimage.LeadingGlobal.arrow_geometry f r i hi).1
  obtain ⟨a,ha,he,t,htg,htriangle,hpb,hflat,hsurj,hlfp,α,hα,hαi,hαt,hαit⟩ := hFactor.2
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  letI := htg
  letI := GroupSchemeKernel.groupObject t
  letI := hα
  letI := hαi
  have hkill : step ≫ t = 1 := by
    rw [← hαt,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  have hInvariant : RightInvariantAffine.action step ≫ t = fst (J1).object (J0).object ≫ t := by
    simp only [RightInvariantAffine.action,MonObj.mul_comp,Category.assoc,hkill,
      MonObj.comp_one,mul_one]
  let P : (J1).object ⊗ (J0).object ≅ pullback t t :=
    tensorIso (Iso.refl _) α ≪≫ GroupKernelPair.iso t
  have hP1 : P.hom ≫ pullback.fst t t = fst (J1).object (J0).object := by
    change ((𝟙 _ ⊗ₘ α.hom) ≫ GroupKernelPair.toPair t) ≫ pullback.fst t t = _
    rw [Category.assoc,GroupKernelPair.toPair_fst,tensorHom_fst,Category.comp_id]
  have hP2 : P.hom ≫ pullback.snd t t = RightInvariantAffine.action step := by
    change ((𝟙 _ ⊗ₘ α.hom) ≫ GroupKernelPair.toPair t) ≫ pullback.snd t t = _
    rw [Category.assoc,GroupKernelPair.toPair_snd,MonObj.comp_mul,tensorHom_fst,Category.comp_id]
    change fst (J1).object (J0).object * ((𝟙 _ ⊗ₘ α.hom) ≫
      (snd (J1).object (GroupSchemeKernel.object t) ≫ GroupSchemeKernel.inclusion t)) = _
    rw [← Category.assoc,tensorHom_snd,Category.assoc,hαt]
    rfl
  refine ⟨a,ha,he,t,htg,htriangle,hpb,hflat,hsurj,hlfp,α,hα,hαi,hαt,hαit,
    hInvariant,⟨P,hP1,hP2⟩,?_⟩
  intro Z m hm
  let m0 : (J1).object ⟶ Z := m
  let j : (J0).object ⟶ (J1).object := step
  change RightInvariantAffine.action j ≫ m0 = fst (J1).object (J0).object ≫ m0 at hm
  letI := hflat
  letI := hsurj
  letI : IsAffine (GroupSchemeKernel.object a).left := by
    letI := GroupSchemeKernel.inclusion_closed a
    exact isAffine_of_isAffineHom (GroupSchemeKernel.inclusion a).left
  letI : IsAffineHom t.left := inferInstance
  apply AffineCoverMorphismDescent.exists_unique_factor t m0
  intro X x y hxy
  obtain ⟨v,hv,_⟩ := GroupKernelPair.unique_difference t X x y hxy
  let z := v ≫ α.inv
  have hz : z ≫ j = v ≫ GroupSchemeKernel.inclusion t := by
    dsimp only [z,j]
    rw [Category.assoc,hαit]
  have hxyN : x * (z ≫ j) = y := by rw [hz]; exact hv
  have heq := congrArg (fun w => lift x z ≫ w) hm
  have hsame : (x * (z ≫ j)) ≫ m0 = x ≫ m0 := by
    simpa only [RightInvariantAffine.action,← Category.assoc,MonObj.comp_mul,lift_fst,lift_snd]
      using heq
  rw [hxyN] at hsame
  exact hsame.symm

end LocalDensityMass.TriangularLeadingSeriesFactor
