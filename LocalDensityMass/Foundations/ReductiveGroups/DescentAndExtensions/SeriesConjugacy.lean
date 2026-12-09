import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SeriesEndpoints
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LayerConjugacy
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagBorelConjugacy

/-! # Two tori over the same quotient are conjugate (background for Milne 17.61)

Setting: the series endpoint comparison series variables (`q : G ⟶ affine B`, the closed factor `f` of the whole kernel with
`hf`, `b`, `c`, `ρ`, `ht`); `D(X) = affine k[X]` with its GIVEN group and `hΔ`, `X` torsion free. `p_m` is
the invariant projection at node `m` of series. Conjugation word: `u⁻¹ * (t * u)` with
`u = toUnit _ ≫ g`, as in one-layer conjugacy theorem and `InnerConjugation.points`.

* `conj_comp`, `conj_conj`, `conj_isMonHom`: the word through a group map, composition of conjugators,
 and the conjugated map is a group map.
* `projection_point_lift` (point lifting, generic): for a normal affine subgroup `j` of an affine smooth group over an
 algebraically closed field, every `k`-point of `object j` lifts along `projection j`.
* `point_lift`: the same at every node of series `f r`.
* `step_conj` (`[CharP k 2]`, closed `f`): at every step `i`, every pair of group maps
 `t₁ t₂ : D(X) ⟶ G` with `t₁ ≫ p_(i+1) = t₂ ≫ p_(i+1)` has `v : 𝟙_ ⟶ G` with
 `(u⁻¹ * (t₁ * u)) ≫ p_i = t₂ ≫ p_i`, `u = toUnit _ ≫ v`. Reverse-inclusion steps: the quotient map is an
 isomorphism ( `quotient_inverse`), `v := 1`. Cut: `successor` gives `a`; on the same
 `a`, `series_binding` (whole kernel square), `layer_embedding` (closed `jN`, clause (ii)) and
 `weight_character` feed ONE call of `exists_conj`; `point_lift` lifts its `k`-point.
* `node_conj` (`[CharP k 2]`, closed `f`): on `series f N`, for every node `m`, group maps with
 `t₁ ≫ p_m = t₂ ≫ p_m` are conjugate by a `k`-point of `G`. Induction upward from node `0` (
 `first_projection_isIso`).
* `exists_conj` (`[CharP k 2]`, closed `f`, `Flat`/`Surjective` `q`): every pair of group maps
 `t₁ t₂ : D(X) ⟶ G` with `t₁ ≫ q = t₂ ≫ q` has `g : 𝟙_ ⟶ G` with `t₂ = u⁻¹ * (t₁ * u)`,
 `u = toUnit _ ≫ g` (Milne 16.27 for series. The last node by `last_factor_isIso`).

No `Mono` premise on `t₁`, `t₂`; no uniqueness of the conjugator. Characteristic two enters only through
the cut case (layer coordinate embedding closed `jN`). -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesConjugacy

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupSeriesConjugacy {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

section Word

variable {k : Type u} [Field k]

/-- The conjugation word through a group map. -/
theorem conj_comp {T E F : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj F]
    (φ : E ⟶ F) [IsMonHom φ] (t u : T ⟶ E) :
    (u⁻¹ * (t * u)) ≫ φ = (u ≫ φ)⁻¹ * ((t ≫ φ) * (u ≫ φ)) := by
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]

/-- Conjugators compose: conjugating by `g`, then by `g'`, is conjugating by `g * g'`. -/
theorem conj_conj {T G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] (t : T ⟶ G)
    (g g' : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    (toUnit T ≫ g')⁻¹ * (((toUnit T ≫ g)⁻¹ * (t * (toUnit T ≫ g))) * (toUnit T ≫ g')) =
      (toUnit T ≫ (g * g'))⁻¹ * (t * (toUnit T ≫ (g * g'))) := by
  rw [MonObj.comp_mul]
  group

/-- The conjugate of a group map by a `k`-point is a group map (`InnerConjugation`). -/
theorem conj_isMonHom {T G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj T] [GrpObj G]
    (t : T ⟶ G) [IsMonHom t] (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G) :
    IsMonHom ((toUnit T ≫ g)⁻¹ * (t * (toUnit T ≫ g))) := by
  haveI := InnerConjugation.group G g
  rw [← InnerConjugation.points G g T t]
  infer_instance

end Word

section PointLift

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] [Smooth G.hom]
  (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)

include hN in
/-- **point lifting, generic.** every `k`-point of the invariant quotient lifts along the invariant projection
(algebraically closed `k`; the projection is surjective, `G` of finite type). -/
theorem projection_point_lift (z : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶
      RightInvariantAffine.object j) :
    ∃ v : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G,
      v ≫ RightInvariantAffine.projection j = z := by
  obtain ⟨-, hsurj⟩ := ClosedFieldInvariantQuotient.flat_surjective j hN
  haveI := hsurj
  haveI : IsAffine (RightInvariantAffine.object j).left := inferInstanceAs (IsAffine (Spec _))
  haveI : LocallyOfFiniteType G.hom := inferInstance
  obtain ⟨v', hv'⟩ := AffineGeometricFinite.closed_field_points_surjective
    (RightInvariantAffine.projection j) ((ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ z)
  have hv'' : v' ≫ RightInvariantAffine.projection j = (ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ z :=
    hv'
  refine ⟨(ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ v', ?_⟩
  rw [Category.assoc, hv'', Iso.inv_hom_id_assoc]

end PointLift

section Series

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance conjKernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance conjKernelHom : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance conjKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance conjGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance conjUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

variable (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N) [IsMonHom f]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
    (Unitriangular.schemePointsMulEquiv k N X (x ≫ f)).val =
      TriangularCharacters.arrays G b c ρ X (x ≫ GroupSchemeKernel.inclusion q))

include ht hf in
/-- **point lifting at every node** of series `f r`: every `k`-point of `Q_m` lifts along `p_m`. -/
theorem point_lift (r m : ℕ) (hm : m < (Unitriangular.Preimage.LeadingGlobal.series f r).length) :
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
    ∀ z : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q),
      ∃ v : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G, v ≫ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) = z := by
  try dsimp only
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
  exact projection_point_lift (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q)
    (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk m hm))

section Step

variable (r i : ℕ) (hi : i + 1 < (Unitriangular.Preimage.LeadingGlobal.series f r).length)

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
/-- **One step of the series** (characteristic two). At every step `i`, every pair of group maps
`t₁ t₂ : D(X) ⟶ G` that agree after `p_(i+1)` agree after `p_i` once `t₁` is conjugated by a suitable
`k`-point `v` of `G`. -/
theorem step_conj [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [IsMulTorsionFree X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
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
    ∀ (t₁ t₂ : affine (A := k) (MonoidAlgebra k X) ⟶ G) [IsMonHom t₁] [IsMonHom t₂],
      t₁ ≫ p1 = t₂ ≫ p1 →
      ∃ v : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G,
        ((toUnit _ ≫ v)⁻¹ * (t₁ * (toUnit _ ≫ v))) ≫ p0 = t₂ ≫ p0 := by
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
  intro t₁ t₂ _ _ h
  -- The step map of series at `i` (`p0 ≫ a = p1`).
  obtain ⟨_, _, _, _, a, ha, he, -, -⟩ :=
    TriangularLeadingQuotientSeries.successor (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
      (ht := ht) (hf := hf) (r := r) (i := i) (hi := hi)
  letI := ha
  have hq : (t₁ ≫ p0) ≫ a = (t₂ ≫ p0) ≫ a := by
    rw [Category.assoc, Category.assoc, he, h]
  rcases SeriesStepLift.label_reverse f _ _ (Unitriangular.Preimage.LeadingGlobal.node_label f r i hi) with
    ⟨ψ, hψ⟩ | ⟨d, cs, ij, hA, hB⟩
  · -- Equal-node and height steps: `a` is an isomorphism, so `t₁` and `t₂` already agree at `p0`.
    have hψ' : ψ ≫ (J0).inclusion = (J1).inclusion := hψ
    have hψG : ψ ≫ j0 = j1 := by
      rw [← Category.assoc, hψ']
    obtain ⟨a', -, -, haa, -⟩ := SeriesStepLift.quotient_inverse j0 j1 hn0 hn1 ψ hψG a he
    have h0 : t₁ ≫ p0 = t₂ ≫ p0 := by
      calc t₁ ≫ p0 = ((t₁ ≫ p0) ≫ a) ≫ a' := by rw [Category.assoc, haa, Category.comp_id]
        _ = ((t₂ ≫ p0) ≫ a) ≫ a' := by rw [hq]
        _ = t₂ ≫ p0 := by rw [Category.assoc, haa, Category.comp_id]
    refine ⟨1, ?_⟩
    rw [MonObj.comp_one, inv_one, one_mul, mul_one]
    exact h0
  · -- Cut: ONE call of one-layer conjugacy theorem on the same `a`, then lift the `k`-point.
    letI := GroupSchemeKernel.groupObject a
    obtain ⟨-, -, hk⟩ :=
      LayerWeight.series_binding (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
        (r := r) (i := i) (hi := hi) a ha he
    obtain ⟨jN, ⟨hjN, -, hc, -, hii⟩, -⟩ :=
      LayerCoordinateEmbedding.layer_embedding (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht)
        (hf := hf) (r := r) (i := i) (hi := hi) (d := d) (cs := cs) (ij := ij) hA hB a ha he
    haveI : IsMonHom ((t₁ ≫ p0) ≫ a) := inferInstance
    obtain ⟨χ, hw⟩ :=
      LayerWeight.weight_character q b c ρ ht f hf (J1).inclusion hn1 ij.val.1 ij.val.2 hΔ
        ((t₁ ≫ p0) ≫ a)
    haveI := hjN
    haveI := hc
    haveI : IsMonHom (GroupSchemeKernel.inclusion a) := GroupSchemeKernel.inclusion_isMonHom a
    haveI : IsMonHom (t₁ ≫ p0) := inferInstance
    haveI : IsMonHom (t₂ ≫ p0) := inferInstance
    obtain ⟨z, hz⟩ := LayerConjugacy.exists_conj hΔ χ a (GroupSchemeKernel.inclusion a) hk jN
      (TriangularLayer.weight q b c ρ ht f hf (J1).inclusion ij.val.1 ij.val.2) hii
      (t₁ ≫ p0) (t₂ ≫ p0) hq hw
    obtain ⟨v, hv⟩ := projection_point_lift j0 hn0 (z ≫ GroupSchemeKernel.inclusion a)
    refine ⟨v, ?_⟩
    rw [conj_comp p0, Category.assoc, hv, hz]

end Step

include ht hf in
/-- **Every node of the series** (characteristic two). On series `f N`, for every node `m`, every
pair of group maps `t₁ t₂ : D(X) ⟶ G` with `t₁ ≫ p_m = t₂ ≫ p_m` is conjugate by a `k`-point `g` of `G`:
`t₂ = u⁻¹ * (t₁ * u)`, `u = toUnit _ ≫ g`. -/
theorem node_conj [IsClosedImmersion f.left] [CharP k 2]
    {X : Type u} [CommGroup X] [IsMulTorsionFree X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X)) :
    ∀ (m : ℕ) (hm : m < (Unitriangular.Preimage.LeadingGlobal.series f N).length),
      letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)).group
      letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)).isMonHom
      letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)).closed
      letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
      letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q).left := by
        change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
        infer_instance
      letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q).left
      letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk m hm))
      letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk m hm))
      ∀ (t₁ t₂ : affine (A := k) (MonoidAlgebra k X) ⟶ G) [IsMonHom t₁] [IsMonHom t₂],
        t₁ ≫ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) = t₂ ≫ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m hm)) ≫ GroupSchemeKernel.inclusion q) →
        ∃ g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G,
          t₂ = (toUnit _ ≫ g)⁻¹ * (t₁ * (toUnit _ ≫ g)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    try dsimp only
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk 0 hm))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk 0 hm))
    intro t₁ t₂ _ _ h
    haveI := SeriesEndpoints.first_projection_isIso (q := q) (f := f) hm
    have h12 : t₁ = t₂ := (cancel_mono _).mp h
    refine ⟨1, ?_⟩
    rw [MonObj.comp_one, inv_one, one_mul, mul_one, h12]
  | succ m ih =>
    intro hm
    try dsimp only
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm)))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm))) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk m (Nat.lt_trans (Nat.lt_succ_self m) hm)))
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)).group
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)).isMonHom
    letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)).closed
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
    letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q).left := by
      change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
      infer_instance
    letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q).left
    letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk (m + 1) hm))
    letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk (m + 1) hm)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk (m + 1) hm))
    intro t₁ t₂ _ _ h
    -- One step (conjugate `t₁` by `v`), then the hypothesis at `m`.
    obtain ⟨v, hv⟩ :=
      step_conj (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) (r := N) (i := m)
        (hi := hm) hΔ t₁ t₂ h
    haveI := conj_isMonHom t₁ v
    obtain ⟨g, hg⟩ := ih (Nat.lt_trans (Nat.lt_succ_self m) hm)
      ((toUnit _ ≫ v)⁻¹ * (t₁ * (toUnit _ ≫ v))) t₂ hv
    refine ⟨v * g, ?_⟩
    rw [hg, conj_conj]

include ht hf in
/-- **Milne 16.27 for series** (characteristic two). With closed `f` and `Flat`/`Surjective` `q`,
every pair of group maps `t₁ t₂ : D(X) ⟶ G` with `t₁ ≫ q = t₂ ≫ q` is conjugate by a `k`-point `g` of
`G`: `t₂ = u⁻¹ * (t₁ * u)`, `u = toUnit _ ≫ g`. No `Mono` premise. No uniqueness of `g`. -/
theorem exists_conj [IsClosedImmersion f.left] [CharP k 2] [Flat q.left] [Surjective q.left]
    {X : Type u} [CommGroup X] [IsMulTorsionFree X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    (t₁ t₂ : affine (A := k) (MonoidAlgebra k X) ⟶ G) [IsMonHom t₁] [IsMonHom t₂]
    (h : t₁ ≫ q = t₂ ≫ q) :
    ∃ g : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G,
      t₂ = (toUnit _ ≫ g)⁻¹ * (t₁ * (toUnit _ ≫ g)) := by
  have h0 : 0 < (Unitriangular.Preimage.LeadingGlobal.series f N).length :=
    Unitriangular.Preimage.LeadingGlobal.series_nonempty f N
  have hl : (Unitriangular.Preimage.LeadingGlobal.series f N).length - 1 <
      (Unitriangular.Preimage.LeadingGlobal.series f N).length := by omega
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)).group
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)).isMonHom
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)).closed
  letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left := by
    change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left
  letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl))
  letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl))
  obtain ⟨qb, -, hpq, hiso⟩ := SeriesEndpoints.last_factor_isIso (q := q) (f := f) (b := b) (c := c)
    (ρ := ρ) (ht := ht) (hf := hf) (r := N) hl
  haveI := hiso
  have hlast : t₁ ≫ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) =
      t₂ ≫ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f N).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) := by
    apply (cancel_mono qb).mp
    rw [Category.assoc, Category.assoc, hpq, h]
  exact node_conj (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf) hΔ _ hl t₁ t₂ hlast

end Series

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesConjugacy
