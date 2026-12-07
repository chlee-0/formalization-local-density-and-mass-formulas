import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.LayerTorusLift
import LocalDensityMass.Foundations.GroupSchemes.LeadingGlobalLabels

/-! # Every step of the triangular quotient series lifts the torus (background for Milne 17.61)

`node_label` gives every adjacent pair of the same series a label: an equal node, a
height comparison (`stage f (d+1) []` to `stage f d (indices n d)`), or a cut. In the first two
cases the next stage is ALSO inside the previous one over `G` (by `𝟙`, resp. By the inverse of `completeIso`). Then the quotient map `a : Q0 ⟶ Q1` is an isomorphism, by the same
`AffineNormalCokernel.universal` and `RightInvariantAffine.scheme_precomposition_injective` that `successor` uses, and every monomorphic group map into `Q1` lifts along `a`.

* `quotient_inverse`, `quotient_lift` (Field `k` only): two normal affine subgroups `j0`, `j1` of an
 affine group `G` with ANY `ψ` such that `ψ ≫ j0 = j1`. For every `a` with `p0 ≫ a = p1` there is a
 group map `b` with `p1 ≫ b = p0`, `a ≫ b = 𝟙`, `b ≫ a = 𝟙`; every monomorphic group map
 `s : T ⟶ Q1` (any group `T`) lifts to `s ≫ b`.
* `label_reverse` (Field `k`): a label is a reverse inclusion or a cut (`hA`, `hB`).
* `iso_step_lift` (no characteristic): the lift at a series step with a reverse inclusion.
* `step_lift` (`[CharP k 2]`, closed `f`): at every step `i` of series, for every `a`
 with `p0 ≫ a = p1`, every monomorphic group map `s : D(X) ⟶ Q1` has a monomorphic group lift
 `s' : D(X) ⟶ Q0` with `s' ≫ a = s`. Reverse cases: `iso_step_lift`; cut case:
 `layer_lift`.

Characteristic two enters only through the cut case. No uniqueness of lifts. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesStepLift

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupSeriesStepLift {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

section Generic

variable {k : Type u} [Field k]
  {G H0 H1 : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H0] [GrpObj H1]
  [IsAffine G.left] [IsAffine H0.left] [IsAffine H1.left]
  (j0 : H0 ⟶ G) (j1 : H1 ⟶ G) [IsMonHom j0] [IsMonHom j1]
  (hN0 : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j0 X).range.Normal)
  (hN1 : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j1 X).range.Normal)

include hN0 hN1 in
/-- **Reverse inclusion makes the quotient map an isomorphism.** If `ψ ≫ j0 = j1` for some `ψ`, every
`a` with `p0 ≫ a = p1` has a group-map inverse `b` with `p1 ≫ b = p0`. -/
theorem quotient_inverse (ψ : H1 ⟶ H0) (hψ : ψ ≫ j0 = j1) :
    letI := RightInvariantAffine.group j0 hN0
    letI := RightInvariantAffine.group j1 hN1
    ∀ a : RightInvariantAffine.object j0 ⟶ RightInvariantAffine.object j1,
      RightInvariantAffine.projection j0 ≫ a = RightInvariantAffine.projection j1 →
      ∃ b : RightInvariantAffine.object j1 ⟶ RightInvariantAffine.object j0, IsMonHom b ∧
        RightInvariantAffine.projection j1 ≫ b = RightInvariantAffine.projection j0 ∧
        a ≫ b = 𝟙 _ ∧ b ≫ a = 𝟙 _ := by
  letI := RightInvariantAffine.group j0 hN0
  letI := RightInvariantAffine.group j1 hN1
  letI := RightInvariantAffine.projection_isMonHom j0 hN0
  letI := RightInvariantAffine.projection_isMonHom j1 hN1
  letI : IsAffine (RightInvariantAffine.object j0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (RightInvariantAffine.object j1).left := inferInstanceAs (IsAffine (Spec _))
  intro a he
  have hkill : j1 ≫ RightInvariantAffine.projection j0 = 1 := by
    rw [← hψ, Category.assoc, AffineNormalCokernel.kills j0 hN0, MonObj.comp_one]
  obtain ⟨b, ⟨hb, hbe⟩, -⟩ := AffineNormalCokernel.universal j1 hN1
    (RightInvariantAffine.object j0) (RightInvariantAffine.projection j0) hkill
  refine ⟨b, hb, hbe, ?_, ?_⟩
  · apply RightInvariantAffine.scheme_precomposition_injective j0 (RightInvariantAffine.object j0)
    change RightInvariantAffine.projection j0 ≫ (a ≫ b) =
      RightInvariantAffine.projection j0 ≫ 𝟙 _
    rw [← Category.assoc, he, hbe, Category.comp_id]
  · apply RightInvariantAffine.scheme_precomposition_injective j1 (RightInvariantAffine.object j1)
    change RightInvariantAffine.projection j1 ≫ (b ≫ a) =
      RightInvariantAffine.projection j1 ≫ 𝟙 _
    rw [← Category.assoc, hbe, he, Category.comp_id]

include hN0 hN1 in
/-- **Lift through an isomorphic quotient step.** With `ψ ≫ j0 = j1`, for every `a` with
`p0 ≫ a = p1`, every monomorphic group map `s : T ⟶ Q1` from ANY group `T` has the monomorphic group
lift `s ≫ b`. No affineness of `T`, torus or characteristic. -/
theorem quotient_lift (ψ : H1 ⟶ H0) (hψ : ψ ≫ j0 = j1) :
    letI := RightInvariantAffine.group j0 hN0
    letI := RightInvariantAffine.group j1 hN1
    ∀ a : RightInvariantAffine.object j0 ⟶ RightInvariantAffine.object j1,
      RightInvariantAffine.projection j0 ≫ a = RightInvariantAffine.projection j1 →
      ∀ {T : Over (NaiveOrthogonal.Base (A := k))} [GrpObj T]
        (s : T ⟶ RightInvariantAffine.object j1) [IsMonHom s] [Mono s],
        ∃ s' : T ⟶ RightInvariantAffine.object j0, IsMonHom s' ∧ Mono s' ∧ s' ≫ a = s := by
  letI := RightInvariantAffine.group j0 hN0
  letI := RightInvariantAffine.group j1 hN1
  intro a he T _ s _ _
  obtain ⟨b, hb, -, hab, hba⟩ := quotient_inverse j0 j1 hN0 hN1 ψ hψ a he
  letI := hb
  haveI : IsIso b := ⟨⟨a, hba, hab⟩⟩
  exact ⟨s ≫ b, inferInstance, inferInstance, by rw [Category.assoc, hba, Category.comp_id]⟩

end Generic

section Labels

variable {k : Type u} [Field k] {n : ℕ}
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]

local instance labelsUTGroup' : GrpObj (Unitriangular.object k n) := Unitriangular.groupObject k n

variable (f : G ⟶ Unitriangular.object k n) [IsMonHom f]

/-- **A label is a reverse inclusion or a cut.** The equal-node and height labels give
`ψ : B ⟶ A` over `G` (`𝟙`, resp. The inverse of `completeIso` with its triangle);
the cut label gives the literal `hA`, `hB` for a torus lift at a cut. -/
theorem label_reverse (A B : WholeCharacterIntersection.Stage G)
    (h : Unitriangular.Preimage.LeadingGlobal.Label f A B) :
    (∃ ψ : B.object ⟶ A.object, ψ ≫ A.inclusion = B.inclusion) ∨
      ∃ (d : ℕ) (cs : List {ij : Fin n × Fin n // ij.2.val = ij.1.val + (d + 1)})
        (ij : {ij : Fin n × Fin n // ij.2.val = ij.1.val + (d + 1)}),
        A = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs) ∧
          B = Unitriangular.Preimage.LeadingGlobal.stage f d cs := by
  rcases h with rfl | ⟨d, rfl, rfl⟩ | ⟨d, cs, ij, rfl, rfl⟩
  · exact Or.inl ⟨𝟙 _, Category.id_comp _⟩
  · exact Or.inl ⟨(Unitriangular.Preimage.LeadingIntersection.completeIso f d).inv,
      (Unitriangular.Preimage.LeadingIntersection.completeIso_triangles f d).2⟩
  · exact Or.inr ⟨d, cs, ij, rfl, rfl⟩

end Labels

section Series

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance stepKernelGroup' : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance stepKernelHom' : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance stepKernelClosed' : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance stepGaGroup' : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance stepUTGroup' : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))
  (r i : ℕ) (hi : i + 1 < (Unitriangular.Preimage.LeadingGlobal.series f r).length)

local notation "J0" => Unitriangular.Preimage.LeadingGlobal.node f r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "J1" => Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)
local notation "j0" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))) ≫
    GroupSchemeKernel.inclusion q
local notation "j1" => WholeCharacterIntersection.Stage.inclusion
  (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (i + 1) hi)) ≫ GroupSchemeKernel.inclusion q
local notation "hn0" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r
  (Fin.mk i (Nat.lt_trans (Nat.lt_succ_self i) hi))
local notation "hn1" => TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (i + 1) hi)
local notation "Q0" => RightInvariantAffine.object j0
local notation "Q1" => RightInvariantAffine.object j1
local notation "p0" => RightInvariantAffine.projection j0
local notation "p1" => RightInvariantAffine.projection j1

include ht hf in
/-- **Lift through a reverse-inclusion step** of series (no characteristic): if the next node
is inside the previous one over the kernel (`ψ`), then for every `a` with `p0 ≫ a = p1`, every
monomorphic group map `s : T ⟶ Q1` lifts to a monomorphic group map `s' : T ⟶ Q0`. -/
theorem iso_step_lift (ψ : (J1).object ⟶ (J0).object) (hψ : ψ ≫ (J0).inclusion = (J1).inclusion) :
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
    ∀ a : Q0 ⟶ Q1, p0 ≫ a = p1 →
      ∀ {T : Over (NaiveOrthogonal.Base (A := k))} [GrpObj T] (s : T ⟶ Q1) [IsMonHom s] [Mono s],
        ∃ s' : T ⟶ Q0, IsMonHom s' ∧ Mono s' ∧ s' ≫ a = s := by
  try dsimp only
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
  have hψG : ψ ≫ j0 = j1 := by
    rw [← Category.assoc, hψ]
  exact quotient_lift j0 j1 hn0 hn1 ψ hψG

include ht hf in
/-- **Every step of series lifts the torus** (characteristic two). At every step `i`, for every
`a : Q0 ⟶ Q1` with `p0 ≫ a = p1` and every monomorphic group map `s : D(X) ⟶ Q1`, there is a
monomorphic group map `s' : D(X) ⟶ Q0` with `s' ≫ a = s`. Equal-node and height steps: `iso_step_lift`;
cuts: `layer_lift`. -/
theorem step_lift [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X)) :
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
    ∀ (a : Q0 ⟶ Q1), IsMonHom a → p0 ≫ a = p1 →
      ∀ (s : affine (A := k) (MonoidAlgebra k X) ⟶ Q1) [IsMonHom s] [Mono s],
        ∃ s' : affine (A := k) (MonoidAlgebra k X) ⟶ Q0, IsMonHom s' ∧ Mono s' ∧ s' ≫ a = s := by
  try dsimp only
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
  intro a ha he s _ _
  rcases label_reverse f _ _ (Unitriangular.Preimage.LeadingGlobal.node_label f r i hi) with
    ⟨ψ, hψ⟩ | ⟨d, cs, ij, hA, hB⟩
  · exact iso_step_lift (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) ψ hψ a he s
  · exact LayerTorusLift.layer_lift (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht)
      (hf := hf) (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hΔ hA hB a ha he s

end Series

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesStepLift
