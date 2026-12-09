import LocalDensityMass.Foundations.GroupSchemes.LeadingGlobalSeries
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ClosedFieldInvariantQuotient
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullbackInitial
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelFactorPullback

/-! Successor maps for the same supplied finite series. The closed steps remain, while the invariant quotients receive group maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.TriangularLeadingQuotientSeries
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
/-- The supplied series stage retains the OLD literal ambient inclusion.
This exposes only associativity, before forming any quotient coordinate algebra. -/
theorem stage_inclusion (d : ℕ)
    (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)}) :
    (Unitriangular.Preimage.LeadingGlobal.stage f d cs).inclusion ≫ GroupSchemeKernel.inclusion q =
      TriangularLeadingInvariantQuotient.inclusion q f d cs := by
  letI : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
    Unitriangular.Preimage.LeadingIntersection.intersectionPreimageGroup f d
  change ((Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
    Unitriangular.Preimage.inclusion (k := k) f d) ≫ GroupSchemeKernel.inclusion q =
      (Unitriangular.Preimage.LeadingIntersection.stage f d cs).inclusion ≫
        (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion q)
  exact Category.assoc _ _ _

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

/-- Closed steps and Ga-kernel/Iso alternatives remain. Quotient
successors retain p and q_F, with whole-kernel pullbacks. No shorter series is asserted. -/
def Successor : Prop :=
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
  IsMonHom step ∧ IsClosedImmersion (step).left ∧ step ≫ (J1).inclusion = (J0).inclusion ∧
  (IsIso step ∨ ∃ χ : (J1).object ⟶ AdditiveGroupScheme.object k,
    IsMonHom χ ∧ IsPullback step (toUnit _) χ η[AdditiveGroupScheme.object k]) ∧
  ∃ a : Q0 ⟶ Q1, ∃ ha : IsMonHom a,
    p0 ≫ a = p1 ∧
    (∀ a' : Q0 ⟶ Q1, p0 ≫ a' = p1 → a' = a) ∧
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j1) Q0 a) ∧
    (NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j1) Q0 a).toRingHom.FaithfullyFlat ∧
    Flat a.left ∧ Surjective a.left ∧ LocallyOfFinitePresentation a.left ∧
    letI := ha
    ∃ qbar0 : Q0 ⟶ AffineEtaleReduction.affine (A := k) B,
    ∃ qbar1 : Q1 ⟶ AffineEtaleReduction.affine (A := k) B,
    ∃ hq0 : IsMonHom qbar0, ∃ hq1 : IsMonHom qbar1,
    p0 ≫ qbar0 = q ∧ p1 ≫ qbar1 = q ∧
    (∀ qb, IsMonHom qb → p0 ≫ qb = q → qb = qbar0) ∧
    (∀ qb, IsMonHom qb → p1 ≫ qb = q → qb = qbar1) ∧
    ∃ hc : a ≫ qbar1 = qbar0,
      letI := hq0
      letI := hq1
      letI := GroupSchemeKernel.groupObject qbar0
      letI := GroupSchemeKernel.groupObject qbar1
      let t := GroupKernelFactor.comparison a qbar1 qbar0 hc
      letI := GroupKernelFactor.comparison_isMonHom a qbar1 qbar0 hc
      letI := GroupSchemeKernel.groupObject t
      IsMonHom t ∧
      t ≫ GroupSchemeKernel.inclusion qbar1 = GroupSchemeKernel.inclusion qbar0 ≫ a ∧
      IsPullback (GroupSchemeKernel.inclusion qbar0).left t.left a.left
        (GroupSchemeKernel.inclusion qbar1).left ∧
      Flat t.left ∧ Surjective t.left ∧ LocallyOfFinitePresentation t.left ∧
      (letI := GroupSchemeKernel.groupObject a
       ∃ E : GroupSchemeKernel.object a ≅ GroupSchemeKernel.object t,
        IsMonHom E.hom ∧ IsMonHom E.inv ∧
        (E.hom ≫ GroupSchemeKernel.inclusion t) ≫ GroupSchemeKernel.inclusion qbar0 =
          GroupSchemeKernel.inclusion a ∧
        E.inv ≫ GroupSchemeKernel.inclusion a =
          GroupSchemeKernel.inclusion t ≫ GroupSchemeKernel.inclusion qbar0)

include ht hf in
/-- Existing normal quotient UP and pullbacks bind the SUPPLIED series.
No reducedness or smoothness of any whole series stage or kernel is used. -/
theorem successor : Successor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
    (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi) := by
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
  obtain ⟨hs,hclosed,hAlt⟩ := Unitriangular.Preimage.LeadingGlobal.arrow_geometry f r i hi
  letI := hs
  have hstep := Unitriangular.Preimage.LeadingGlobal.arrow_triangle f r i hi
  have hstepG : step ≫ j1 = j0 := by
    rw [← Category.assoc,hstep]
  have hkill : j0 ≫ p1 = 1 := by
    rw [← hstepG,Category.assoc,AffineNormalCokernel.kills j1 hn1,MonObj.comp_one]
  obtain ⟨a,⟨ha,he⟩,hu⟩ := AffineNormalCokernel.universal j0 hn0 Q1 p1 hkill
  letI := ha
  have hinj : Function.Injective
      (NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j1) Q0 a) := by
    intro x y hxy
    have hpi : Function.Injective
        (NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j1) G p1) := by
      rw [RightInvariantAffine.projection_coordinates]
      exact Subtype.val_injective
    apply hpi
    have hc := NaiveOrthogonal.affineOverHomEquiv_comp (RightInvariantAffine.invariants j1) p0 a
    have htriangle := congrArg (fun z : G ⟶ Q1 =>
      NaiveOrthogonal.affineOverHomEquiv (RightInvariantAffine.invariants j1) G z) he
    have hcoordinates := htriangle.symm.trans hc
    rw [hcoordinates]
    exact congrArg (NaiveOrthogonal.globalPullback p0) hxy
  letI : Smooth (Q0).hom := ClosedFieldInvariantQuotient.smooth j0 hn0
  letI : Smooth (Q1).hom := ClosedFieldInvariantQuotient.smooth j1 hn1
  letI : Algebra.Smooth k (NaiveOrthogonal.globalRing Q0) := AffineReducedField.global_smooth Q0
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing Q0) := SmoothFieldReduced.reduced (K := k)
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (RightInvariantAffine.invariants j1)) :=
    RightInvariantAffine.group j1 hn1
  letI : IsMonHom (a : Q0 ⟶ AffineEtaleReduction.affine (A := k)
      (RightInvariantAffine.invariants j1)) := ha
  have hImage := @ClosedFieldAffineGroupImage.finiteType_and_faithfullyFlat k
    inferInstance inferInstance Q0 (RightInvariantAffine.group j0 hn0)
    inferInstance inferInstance inferInstance (RightInvariantAffine.invariants j1)
    inferInstance inferInstance (RightInvariantAffine.group j1 hn1) a ha hinj
  have hff := hImage.2
  obtain ⟨hflat,hsurj⟩ := FaithfulAffineEqualizer.flat_surjective_of_faithfullyFlat a hff
  have hlfp := AffineGroupFlatNeighborhood.map_finitePresentation a
  letI : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
    inferInstanceAs (IsAffine (Spec _))
  have hqkill0 : j0 ≫ q = 1 := by
    rw [Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  have hqkill1 : j1 ≫ q = 1 := by
    rw [Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  obtain ⟨qbar0,⟨hq0,he0⟩,hu0⟩ := AffineNormalCokernel.universal j0 hn0 _ q hqkill0
  obtain ⟨qbar1,⟨hq1,he1⟩,hu1⟩ := AffineNormalCokernel.universal j1 hn1 _ q hqkill1
  letI := hq0
  letI := hq1
  have hc : a ≫ qbar1 = qbar0 := by
    apply RightInvariantAffine.scheme_precomposition_injective j0
      (AffineEtaleReduction.affine (A := k) B)
    change p0 ≫ (a ≫ qbar1) = p0 ≫ qbar0
    rw [← Category.assoc,he,he1,he0]
  letI := GroupSchemeKernel.groupObject qbar0
  letI := GroupSchemeKernel.groupObject qbar1
  let t := GroupKernelFactor.comparison a qbar1 qbar0 hc
  letI := GroupKernelFactor.comparison_isMonHom a qbar1 qbar0 hc
  letI := GroupSchemeKernel.groupObject t
  letI := GroupSchemeKernel.groupObject a
  have hpb := GroupKernelFactor.scheme_isPullback a qbar1 qbar0 hc
  let E := GroupKernelFactor.kernelIso a qbar1 qbar0 hc
  have hE := GroupKernelFactor.kernelIso_group a qbar1 qbar0 hc
  refine ⟨hs,hclosed,hstep,hAlt,a,ha,he,?_,hinj,hff,hflat,hsurj,hlfp,
    qbar0,qbar1,hq0,hq1,he0,he1,(fun qb hqb heqb => hu0 qb ⟨hqb,heqb⟩),
    (fun qb hqb heqb => hu1 qb ⟨hqb,heqb⟩),hc,
    GroupKernelFactor.comparison_isMonHom a qbar1 qbar0 hc,
    GroupKernelFactor.comparison_triangle a qbar1 qbar0 hc,hpb,
    MorphismProperty.of_isPullback (P := @Flat) hpb hflat,
    MorphismProperty.of_isPullback (P := @Surjective) hpb hsurj,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb hlfp,
    E,hE.1,hE.2,?_,GroupKernelFactor.kernelToOld_triangle a qbar1 qbar0 hc⟩
  · intro a' ha'
    apply RightInvariantAffine.scheme_precomposition_injective j0 Q1
    exact ha'.trans he.symm
  · change (GroupKernelFactor.oldToKernel a qbar1 qbar0 hc ≫ GroupSchemeKernel.inclusion t) ≫
      GroupSchemeKernel.inclusion qbar0 = GroupSchemeKernel.inclusion a
    rw [GroupKernelFactor.oldToKernel_triangle,GroupKernelFactor.oldToSource_triangle]

end LocalDensityMass.TriangularLeadingQuotientSeries
