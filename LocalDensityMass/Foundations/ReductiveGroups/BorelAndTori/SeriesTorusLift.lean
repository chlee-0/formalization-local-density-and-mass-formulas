import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SeriesStepLift

/-! # The torus lifts through the whole series (background for Milne 17.61)

* `series_lift`: for series `f r` with closed `f`, in characteristic two, with a FIXED
 `h0 : 0 < length`: for every node `m` (proof `hm`), every monomorphic group map `s : D(X) ⟶ Q_m`
 (`D(X)` with its GIVEN group and `hΔ`) has a monomorphic group lift `s' : D(X) ⟶ Q_0` together with a
 group map `e : Q_0 ⟶ Q_m` with `p_0 ≫ e = p_m` and `s' ≫ e = s`. Induction on `m`: at `0` the identity;
 at `m + 1` `successor` gives the step map `a` with `p_m ≫ a = p_{m+1}`, `step_lift`
 lifts `s` along `a`, and the hypothesis at `m` lifts further. The new `e` is `e ≫ a`.

Characteristic two enters only through one-step torus lift's cut case; Criterion `k` outside characteristic two is not
proved or retired. No uniqueness of lifts. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesTorusLift

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupSeriesTorusLift {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

section Series

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance torusKernelGroup' : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance torusKernelHom' : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance torusKernelClosed' : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance torusGaGroup' : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance torusUTGroup' : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))
  (r : ℕ)

include ht hf in
/-- **The torus lifts through the whole series** (characteristic two). With a fixed `h0 : 0 < length`,
for every node `m`, every monomorphic group map `s : D(X) ⟶ Q_m` has a monomorphic group lift
`s' : D(X) ⟶ Q_0` and a group map `e : Q_0 ⟶ Q_m` with `p_0 ≫ e = p_m` and `s' ≫ e = s`. -/
theorem series_lift [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    (h0 : 0 < (Unitriangular.Preimage.LeadingGlobal.series f r).length) :
    ∀ (m : ℕ) (hm : m < (Unitriangular.Preimage.LeadingGlobal.series f r).length),
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).group
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).isMonHom
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).closed
      letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
      letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left := by
        change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
        infer_instance
      letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left
      letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
      letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)).group
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)).isMonHom
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)).closed
      letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
      letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q).left := by
        change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
        infer_instance
      letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q).left
      letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk m hm))
      letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk m hm))
      ∀ (s : affine (A := k) (MonoidAlgebra k X) ⟶ RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q)) [IsMonHom s] [Mono s],
        ∃ s' : affine (A := k) (MonoidAlgebra k X) ⟶ RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q), IsMonHom s' ∧ Mono s' ∧
          ∃ e : RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) ⟶ RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q), IsMonHom e ∧
            RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) ≫ e = RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) ∧ s' ≫ e = s := by
  intro m
  induction m with
  | zero =>
    intro hm
    try dsimp only
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 hm))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 hm))
    intro s _ _
    exact ⟨s, inferInstance, inferInstance, 𝟙 _, inferInstance, Category.comp_id _, Category.comp_id _⟩
  | succ m ih =>
    intro hm
    try dsimp only
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk 0 h0))
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm)))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm)))
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (m + 1) hm))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk (m + 1) hm))
    intro s _ _
    -- The step map of series at `m` (`p_m ≫ a = p_{m+1}`).
    obtain ⟨_, _, _, _, a, ha, he, -⟩ :=
      TriangularLeadingQuotientSeries.successor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
        (ht := ht) (hf := hf) (r := r) (i := m) (hi := hm)
    -- One step, then the hypothesis at `m`.
    obtain ⟨t, htm, htmono, hts⟩ :=
      SeriesStepLift.step_lift (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
        (r := r) (i := m) (hi := hm) hΔ a ha he s
    haveI := htm
    haveI := htmono
    obtain ⟨s', hs', hsm, e, he', hpe, hse⟩ := ih (Nat.lt_trans (Nat.lt_succ_self m) hm) t
    haveI := he'
    haveI := ha
    refine ⟨s', hs', hsm, e ≫ a, inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, hpe, he]
    · rw [← Category.assoc, hse, hts]

end Series

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesTorusLift
