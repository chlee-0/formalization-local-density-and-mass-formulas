import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TriangularLayerConjugation
import LocalDensityMass.Geometry.Kernel.Quotients.AffineGaKernelQuotient
import LocalDensityMass.Foundations.Unipotence.LeadingLayerAdditiveEmbedding

/-! # The layer coordinate `jN` is an embedding (background for Milne 17.61)

Data: `TriangularLeadingSeriesFactor` data and a cut step `i → i+1` of the
series (`hA`, `hB`), exactly as in `layer_hconj`; `a : Q0 ⟶ Q1` with `p0 ≫ a = p1`.

* `cut_isPullback`: at a cut, the step `s` (any `s` with `s ≫ S1.inclusion =
  S0.inclusion`) has the whole Ga-kernel square `IsPullback s (toUnit _) l η` for every `l` with the
 leading comparison (`WholeCharacterIntersection.step_geometry`). `Field k` only.
* `layer_coordinate_mono`: every group map `jN : ker a ⟶ Ga` with triangular layer conjugation's comparison clause (i) has
 trivial whole kernel and is `Mono`, in every characteristic (`factor_kernel_mono` with
 `q := t`, `n := step`, `χ := t ≫ jN`; the whole square of `t` from the same factor package).
* `layer_coordinate_closed`: under `[CharP k 2]`, `IsClosedImmersion jN.left` (`AdditiveMonomorphismImage.closed`; `PerfectRing k 2` is inferred from `IsAlgClosed k`).
* `layer_hconj_mono`, `layer_embedding`: triangular layer conjugation's unique `jN` with clauses (i)/(ii), extended by `Mono jN`
 (every characteristic) and by `IsClosedImmersion jN.left` (characteristic two).

Closedness is proved only in characteristic two. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerCoordinateEmbedding

universe u

attribute [local instance] Over.cartesianMonoidalCategory

section Stage

variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]

local instance stageKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) :=
  GroupSchemeKernel.groupObject (k := k) q
local instance stageKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) :=
  GroupSchemeKernel.inclusion_isMonHom (k := k) q

variable {N : ℕ}

local instance stageUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f] (d : ℕ)

local instance stageDepthGroup : GrpObj (Unitriangular.Depth.object k N d) :=
  Unitriangular.Depth.groupObject k N d
local instance stageDepthHom : IsMonHom (Unitriangular.Depth.inclusion k N d) :=
  Unitriangular.Depth.inclusion_isMonHom k N d
local instance stageDepthClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left :=
  Unitriangular.Depth.inclusion_closed k N d
local instance stageDepthMono : Mono (Unitriangular.Depth.inclusion k N d) :=
  Over.mono_of_mono_left _
local instance stagePreimageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageClosed :
    IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance stagePreimageMono : Mono (Unitriangular.Preimage.inclusion (k := k) f d) :=
  Over.mono_of_mono_left _
local instance stageGaGroup : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

variable (cs : List {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})
  (ij : {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})

local notation "LJ" => Unitriangular.Preimage.LeadingIntersection.stage f d cs

/-- **The whole Ga-kernel square of a cut.** For any copies `S0`, `S1` of global stages
`stage f d (ij :: cs)` and `stage f d cs`, every `s` over the inclusions and every `l` with the leading comparison on every test, `s` is the whole kernel of `l`. `s` is the `WholeCharacterIntersection.projection` and `l` is the coordinate `ij`. -/
theorem cut_isPullback
    (S0 S1 : WholeCharacterIntersection.Stage (GroupSchemeKernel.object (k := k) q))
    (hS0 : S0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hS1 : S1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs)
    (s : S0.object ⟶ S1.object) (hs : s ≫ S1.inclusion = S0.inclusion)
    (l : S1.object ⟶ AdditiveGroupScheme.object k)
    (hl : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ S1.object) (y : X ⟶ (LJ).object),
      x ≫ S1.inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
        x ≫ l = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) :
    IsPullback s (toUnit _) l η[AdditiveGroupScheme.object k] := by
  subst hS0 hS1
  obtain ⟨_, _, hg⟩ := WholeCharacterIntersection.step_geometry (LJ)
    (Unitriangular.Preimage.LeadingIntersection.character f d ij)
  have hm : Mono (Unitriangular.Preimage.LeadingGlobal.stage f d cs).inclusion := by
    have := (Unitriangular.Preimage.LeadingGlobal.stage f d cs).closed
    exact Over.mono_of_mono_left _
  -- The cut projection, typed between the global records (the same objects).
  let p : (Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs)).object ⟶
      (Unitriangular.Preimage.LeadingGlobal.stage f d cs).object :=
    WholeCharacterIntersection.projection (LJ)
      (Unitriangular.Preimage.LeadingIntersection.character f d ij)
  have hp : p ≫ (Unitriangular.Preimage.LeadingGlobal.stage f d cs).inclusion =
      (Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs)).inclusion :=
    (Category.assoc (WholeCharacterIntersection.projection (LJ)
      (Unitriangular.Preimage.LeadingIntersection.character f d ij)) (LJ).inclusion
      (Unitriangular.Preimage.inclusion (k := k) f d)).symm
  have hsp : s = p :=
    (cancel_mono (Unitriangular.Preimage.LeadingGlobal.stage f d cs).inclusion).mp
      (hs.trans hp.symm)
  -- The literal coordinate, typed on the global record.
  let l0 : (Unitriangular.Preimage.LeadingGlobal.stage f d cs).object ⟶
      AdditiveGroupScheme.object k :=
    (LJ).inclusion ≫ Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2
  have hl0 : l = l0 := by
    have h := hl _ (𝟙 _) (𝟙 _) rfl
    exact (Category.id_comp l).symm.trans (h.trans (Category.id_comp _))
  rw [hsp, hl0]
  exact hg

end Stage

section Layer

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance layerKernelGroup' : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance layerKernelHom' : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance layerKernelClosed' : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance layerGaGroup' : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance layerUTGroup' : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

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
  (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})
  (ij : {ij : Fin N × Fin N // ij.2.val = ij.1.val + (d + 1)})

local instance layerDepthGroup' : GrpObj (Unitriangular.Depth.object k N d) :=
  Unitriangular.Depth.groupObject k N d
local instance layerDepthHom' : IsMonHom (Unitriangular.Depth.inclusion k N d) :=
  Unitriangular.Depth.inclusion_isMonHom k N d
local instance layerDepthClosed' : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left :=
  Unitriangular.Depth.inclusion_closed k N d
local instance layerDepthMono' : Mono (Unitriangular.Depth.inclusion k N d) :=
  Over.mono_of_mono_left _
local instance layerPreimageGroup' : GrpObj (Unitriangular.Preimage.object (k := k) f d) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageHom' : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageClosed' :
    IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
  ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
local instance layerPreimageMono' : Mono (Unitriangular.Preimage.inclusion (k := k) f d) :=
  Over.mono_of_mono_left _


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
local notation "step" => Unitriangular.Preimage.LeadingGlobal.arrow f r i hi
local notation "LJ" => Unitriangular.Preimage.LeadingIntersection.stage f d cs


include ht hf in
/-- **`jN` is Mono, in every characteristic.** At a cut step, for every `a : Q0 ⟶ Q1` with
`p0 ≫ a = p1`, every group map `jN : ker a ⟶ Ga` with triangular layer conjugation's comparison clause (i) on every test has
trivial whole kernel and is a monomorphism. -/
theorem layer_coordinate_mono [IsClosedImmersion f.left]
    (hA : J0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hB : J1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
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
    ∀ (a : Q0 ⟶ Q1) (ha : IsMonHom a), p0 ≫ a = p1 →
      letI := ha
      letI := GroupSchemeKernel.groupObject a
      ∀ (jN : GroupSchemeKernel.object a ⟶ AdditiveGroupScheme.object k) (hjN : IsMonHom jN),
        (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
            (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
          z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
          x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          z ≫ jN = y ≫ ((LJ).inclusion ≫
            Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) →
        letI := hjN
        letI := GroupSchemeKernel.groupObject jN
        (𝟙 (GroupSchemeKernel.object jN) = 1) ∧ Mono jN := by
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
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he jN hjN hi'
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  letI := hjN
  -- The same factor package of series step (as in `layer_hconj`).
  obtain ⟨_, a', _, he', t, htg, htri, _, htf, hts, _, α, _, _, _, hαit, _, _, _⟩ :=
    TriangularLeadingSeriesFactor.quotient (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
      (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  have haa : a' = a := RightInvariantAffine.precomposition_injective j0 (he'.trans he.symm)
  subst a'
  letI := htg
  letI := GroupSchemeKernel.groupObject t
  letI : IsMonHom step := (Unitriangular.Preimage.LeadingGlobal.arrow_geometry f r i hi).1
  letI := GroupSchemeKernel.inclusion_closed a
  letI : IsAffine (GroupSchemeKernel.object a).left :=
    isAffine_of_isAffineHom (GroupSchemeKernel.inclusion a).left
  -- The whole kernel square of `t` (`TriangularLeadingFactorCharacter` template).
  have hkt : IsPullback step (toUnit _) t η[GroupSchemeKernel.object a] :=
    (IsPullback.of_hasPullback t η[GroupSchemeKernel.object a]).of_iso
      α.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      hαit.symm (by exact Subsingleton.elim _ _) (by simp) (by simp)
  -- The literal leading comparison of `t ≫ jN`, from clause (i) and the factor triangle.
  have hcmp : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
      (y : X ⟶ (LJ).object),
      x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
        x ≫ (t ≫ jN) = y ≫ ((LJ).inclusion ≫
          Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2) := by
    intro X x y hxy
    rw [← Category.assoc x t jN]
    exact hi' X x (x ≫ t) y (by rw [Category.assoc x t, htri]) hxy
  -- The whole Ga-kernel square of the same step for `t ≫ jN`.
  have hkχ : IsPullback step (toUnit _) (t ≫ jN) η[AdditiveGroupScheme.object k] :=
    cut_isPullback (q := q) (f := f) (d := d) (cs := cs) (ij := ij) (J0) (J1) hA hB step
      (Unitriangular.Preimage.LeadingGlobal.arrow_triangle f r i hi) (t ≫ jN) hcmp
  exact AffineGaKernelQuotient.factor_kernel_mono t step hkt (t ≫ jN) hkχ htf hts jN rfl

include ht hf in
/-- **`jN` is a closed immersion in characteristic two.** Under `[CharP k 2]` (with `IsAlgClosed k`,
so `PerfectRing k 2` is inferred), every `jN` as in `layer_coordinate_mono` is a closed immersion. -/
theorem layer_coordinate_closed [IsClosedImmersion f.left] [CharP k 2]
    (hA : J0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hB : J1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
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
    ∀ (a : Q0 ⟶ Q1) (ha : IsMonHom a), p0 ≫ a = p1 →
      letI := ha
      letI := GroupSchemeKernel.groupObject a
      ∀ (jN : GroupSchemeKernel.object a ⟶ AdditiveGroupScheme.object k) (hjN : IsMonHom jN),
        (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
            (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
          z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
          x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          z ≫ jN = y ≫ ((LJ).inclusion ≫
            Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) →
        IsClosedImmersion jN.left := by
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
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he jN hjN hi'
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  letI := hjN
  have hm : Mono jN :=
    (layer_coordinate_mono (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he jN hjN hi').2
  letI := GroupSchemeKernel.inclusion_closed a
  letI : IsAffine (GroupSchemeKernel.object a).left :=
    isAffine_of_isAffineHom (GroupSchemeKernel.inclusion a).left
  letI : Smooth (Q0).hom := ClosedFieldInvariantQuotient.smooth j0 hn0
  letI : LocallyOfFiniteType (GroupSchemeKernel.object a).hom := (GroupSchemeKernel.geometry a).2
  exact AdditiveMonomorphismImage.closed jN

include ht hf in
/-- Triangular layer conjugation's UNIQUE layer coordinate, with clauses (i) and (ii) EXACTLY as in `layer_hconj`, is Mono in
every characteristic. -/
theorem layer_hconj_mono [IsClosedImmersion f.left]
    (hA : J0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hB : J1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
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
    ∀ (a : Q0 ⟶ Q1) (ha : IsMonHom a), p0 ≫ a = p1 →
      letI := ha
      letI := GroupSchemeKernel.groupObject a
      ∃! jN : GroupSchemeKernel.object a ⟶ AdditiveGroupScheme.object k,
        IsMonHom jN ∧ Mono jN ∧
        (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
            (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
          z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
          x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          z ≫ jN = y ≫ ((LJ).inclusion ≫
            Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) ∧
        ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ Q0)
          (x y : Y ⟶ GroupSchemeKernel.object a),
          y ≫ GroupSchemeKernel.inclusion a = e⁻¹ * ((x ≫ GroupSchemeKernel.inclusion a) * e) →
          TwistedDefect.val (y ≫ jN) =
            TwistedDefect.val (e ≫ a ≫
              TriangularLayer.weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) *
              TwistedDefect.val (x ≫ jN) := by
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
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  obtain ⟨jN, ⟨hjN, hi', hii⟩, hu⟩ :=
    TriangularLayer.layer_hconj (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he
  have hm : Mono jN :=
    (layer_coordinate_mono (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he jN hjN hi').2
  exact ⟨jN, ⟨hjN, hm, hi', hii⟩, fun j' h' => hu j' ⟨h'.1, h'.2.2.1, h'.2.2.2⟩⟩

include ht hf in
/-- **The layer embedding in characteristic two.** triangular layer conjugation's UNIQUE layer coordinate, with clauses (i) and
(ii) EXACTLY as in `layer_hconj`, is a Mono closed immersion: the `j` form general kernel layer lift consumes. -/
theorem layer_embedding [IsClosedImmersion f.left] [CharP k 2]
    (hA : J0 = Unitriangular.Preimage.LeadingGlobal.stage f d (ij :: cs))
    (hB : J1 = Unitriangular.Preimage.LeadingGlobal.stage f d cs) :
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
    ∀ (a : Q0 ⟶ Q1) (ha : IsMonHom a), p0 ≫ a = p1 →
      letI := ha
      letI := GroupSchemeKernel.groupObject a
      ∃! jN : GroupSchemeKernel.object a ⟶ AdditiveGroupScheme.object k,
        IsMonHom jN ∧ Mono jN ∧ IsClosedImmersion jN.left ∧
        (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (J1).object)
            (z : X ⟶ GroupSchemeKernel.object a) (y : X ⟶ (LJ).object),
          z ≫ GroupSchemeKernel.inclusion a = x ≫ j1 ≫ p0 →
          x ≫ (J1).inclusion = y ≫ ((LJ).inclusion ≫ Unitriangular.Preimage.inclusion (k := k) f d) →
          z ≫ jN = y ≫ ((LJ).inclusion ≫
            Unitriangular.Preimage.Leading.map f d ij.val.1 ij.val.2)) ∧
        ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ Q0)
          (x y : Y ⟶ GroupSchemeKernel.object a),
          y ≫ GroupSchemeKernel.inclusion a = e⁻¹ * ((x ≫ GroupSchemeKernel.inclusion a) * e) →
          TwistedDefect.val (y ≫ jN) =
            TwistedDefect.val (e ≫ a ≫
              TriangularLayer.weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) *
              TwistedDefect.val (x ≫ jN) := by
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
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  obtain ⟨jN, ⟨hjN, hm, hi', hii⟩, hu⟩ :=
    layer_hconj_mono (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he
  have hc : IsClosedImmersion jN.left :=
    layer_coordinate_closed (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he jN hjN hi'
  exact ⟨jN, ⟨hjN, hm, hc, hi', hii⟩, fun j' h' => hu j' ⟨h'.1, h'.2.1, h'.2.2.2⟩⟩

end Layer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerCoordinateEmbedding
