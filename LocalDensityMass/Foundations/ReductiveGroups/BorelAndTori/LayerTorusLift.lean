import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.KernelLayerLift
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.LayerWeightCharacter
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerCoordinateEmbedding

/-! # The torus lifts through one cut of the triangular quotient series (background for Milne 17.61)

Data: `TriangularLeadingSeriesFactor` data with closed `f`, a cut step `i → i+1`
of series (`hA`, `hB`), exactly as in `layer_hconj` and `layer_embedding`, and
`D(X) = affine k[X]` with its GIVEN group and `hΔ`.

* `layer_lift`: for every `a : Q0 ⟶ Q1` with `p0 ≫ a = p1` and every monomorphic group map
 `s : D(X) ⟶ Q1`, there is a monomorphic group map `s' : D(X) ⟶ Q0` with `s' ≫ a = s`. On the same `a`:
 `series_binding` (flat, surjective, whole kernel square); `layer_embedding` (the UNIQUE
 layer coordinate `jN`: Mono closed immersion with the inverse-right clause (ii));
 `weight_character` at `s₀ := s` for the same quotient group `RightInvariantAffine.group j1 hn1`
 (`s ≫ weight = character χ`); then one call of `exists_lift` with `q := a`, `N := ker a`,
 `j := jN`. No character, weight, coordinate, kernel square, flatness or conjugation law is a caller
 input.
* `exists_step_lift`: the same without a given `a`: `successor` gives the UNIQUE `a` with
 `p0 ≫ a = p1`, and every monomorphic torus `s : D(X) ⟶ Q1` lifts along it.

Closedness of `jN` is proved only in characteristic two, so both results carry `[CharP k 2]`. Both results concern cut steps. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerTorusLift

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupLayerTorusLift {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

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
/-- **The torus lifts through one cut** (characteristic two). For every `a : Q0 ⟶ Q1` with
`p0 ≫ a = p1` and every monomorphic group map `s : D(X) ⟶ Q1`, there is a monomorphic group map
`s' : D(X) ⟶ Q0` with `s' ≫ a = s`. -/
theorem layer_lift [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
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
  letI : IsAffine (Q0).left := inferInstanceAs (IsAffine (Spec _))
  letI : IsAffine (Q1).left := inferInstanceAs (IsAffine (Spec _))
  intro a ha he
  letI := ha
  letI := GroupSchemeKernel.groupObject a
  intro s _ _
  -- The same `a`: flat, surjective, whole kernel square.
  obtain ⟨hflat, hsurj, hk⟩ :=
    LayerWeight.series_binding (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := r) (i := i) (hi := hi) a ha he
  -- The UNIQUE layer coordinate on `ker a`: Mono closed immersion, clause (ii).
  obtain ⟨jN, ⟨hjN, -, hc, -, hii⟩, -⟩ :=
    LayerCoordinateEmbedding.layer_embedding (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht)
      (hf := hf) (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he
  -- The descended weight along `s` is a character (layer weight character, same quotient group `j1`, `hn1`).
  obtain ⟨χ, hw⟩ :=
    LayerWeight.weight_character q b c ρ ht f hf (J1).inclusion hn1 ij.val.1 ij.val.2 hΔ s
  haveI := hjN
  haveI := hc
  haveI := hflat
  haveI := hsurj
  haveI : IsMonHom (GroupSchemeKernel.inclusion a) := GroupSchemeKernel.inclusion_isMonHom a
  -- One call of general kernel layer lift with `q := a`, `N := ker a`, `j := jN`; clause (ii) is `hconj`.
  exact KernelLayerLift.exists_lift hΔ χ a s (GroupSchemeKernel.inclusion a) hk jN
    (TriangularLayer.weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) hw hii

include ht hf in
/-- **The cut step of series lifts every torus** (characteristic two): the UNIQUE `a` with
`p0 ≫ a = p1` (`successor`) has a monomorphic group lift of every monomorphic group map
`s : D(X) ⟶ Q1`. -/
theorem exists_step_lift [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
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
    ∃ a : Q0 ⟶ Q1, IsMonHom a ∧ p0 ≫ a = p1 ∧ (∀ a' : Q0 ⟶ Q1, p0 ≫ a' = p1 → a' = a) ∧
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
  obtain ⟨_, _, _, _, a, ha, he, hu, -⟩ :=
    TriangularLeadingQuotientSeries.successor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
      (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  exact ⟨a, ha, he, hu,
    layer_lift (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) (r := r) (i := i)
      (hi := hi) (d := d) (cs := cs) (ij := ij) hΔ hA hB a ha he⟩

end Layer

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerTorusLift
