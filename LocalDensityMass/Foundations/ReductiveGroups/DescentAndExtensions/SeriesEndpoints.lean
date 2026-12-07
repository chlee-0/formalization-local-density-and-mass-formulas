import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.SeriesTorusLift

/-! # The two endpoints of the series and the torus section (background for Milne 17.61)

* `affineMap_isIso_of_bijective`: the affine map of a bijective algebra map is an isomorphism.
* `projection_isIso_of_trivial` (generic): if every point of `H` maps to `1` under `j`, the invariant
 projection `G ⟶ object j` is an isomorphism.
* `quotient_isIso_of_kernel` (generic): for a group map `q : G ⟶ affine B` with faithfully flat coefficient
 map and a normal `j` through which every point of the kernel of `q` factors, every `qbar` with
 `projection j ≫ qbar = q` is an isomorphism (`AffineKernelRelation.inclusion_surjective`,
 in `FaithfulAffineEqualizer`).
* `first_projection_isIso`: for series `f N` (closed `f`), `p_0 : G ⟶ Q_0` is an isomorphism.
* `last_factor_isIso`: for `Flat`/`Surjective` `q` and any `r`, the group factor `qb : Q_last ⟶ affine B`
 of `q` exists and is an isomorphism.
* `torus_section`: in characteristic two, with closed `f` and `Flat`/`Surjective` `q`, every monomorphic
 group map `t : D(X) ⟶ affine B` (`D(X)` with its GIVEN group and `hΔ`) has a monomorphic group lift
 `σ : D(X) ⟶ G` with `σ ≫ q = t` ( `series_lift` on `series f N`, then both endpoints).

Characteristic two enters only through torus lift along the series in `torus_section`; Criterion `k` outside characteristic two is
not proved or retired. `σ` is not unique; its image is not shown closed or maximal. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesEndpoints

universe u

attribute [local instance] Over.cartesianMonoidalCategory

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupSeriesEndpoints {X : Type u} [CommGroup X] :
    Monoid X :=
  CommMonoid.toMonoid

section Generic

variable {k : Type u} [Field k]

/-- The affine map of the identity algebra map is the identity. -/
theorem affineMap_id (T : Type u) [CommRing T] [Algebra k T] :
    affineMap (AlgHom.id k T) = 𝟙 (affine (A := k) T) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (AlgHom.id k T).toRingHom) = 𝟙 _
  exact Spec.map_id _

/-- The affine map of a bijective algebra map is an isomorphism (inverse: the inverse algebra map). -/
theorem affineMap_isIso_of_bijective {T U : Type u} [CommRing T] [CommRing U] [Algebra k T]
    [Algebra k U] (φ : T →ₐ[k] U) (hφ : Function.Bijective φ) : IsIso (affineMap φ) := by
  let e := AlgEquiv.ofBijective φ hφ
  refine ⟨⟨affineMap (e.symm : U →ₐ[k] T), ?_, ?_⟩⟩
  · rw [← affineMap_comp]
    convert affineMap_id (k := k) U
    ext x
    exact e.apply_symm_apply x
  · rw [← affineMap_comp]
    convert affineMap_id (k := k) T
    ext x
    exact e.symm_apply_apply x

/-- **Trivial subgroup.** If every point of `H` maps to `1` under `j`, the invariant projection
`G ⟶ object j` is an isomorphism. No normality or group structure on `H` is used. -/
theorem projection_isIso_of_trivial {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
    [IsAffine G.left] (j : H ⟶ G)
    (hj : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ H), x ≫ j = 1) :
    IsIso (RightInvariantAffine.projection j) := by
  have ha : RightInvariantAffine.action j = fst G H := by
    rw [RightInvariantAffine.action, hj (G ⊗ H) (snd G H), mul_one]
  obtain ⟨r, hr, -⟩ :=
    RightInvariantAffine.existsUnique_scheme_factor j G (𝟙 G) (by rw [ha])
  letI : IsAffine (RightInvariantAffine.object j).left := inferInstanceAs (IsAffine (Spec _))
  refine ⟨⟨r, hr, ?_⟩⟩
  apply RightInvariantAffine.scheme_precomposition_injective j (RightInvariantAffine.object j)
  change RightInvariantAffine.projection j ≫ r ≫ RightInvariantAffine.projection j =
    RightInvariantAffine.projection j ≫ 𝟙 _
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- **Whole kernel.** Let `q : G ⟶ affine B` be a group map with faithfully flat coefficient map, and
`j : H ⟶ G` a normal group map through which every point of the kernel of `q` factors. Then every
`qbar : object j ⟶ affine B` with `projection j ≫ qbar = q` is an isomorphism. -/
theorem quotient_isIso_of_kernel {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
    [IsAffine G.left] [IsAffine H.left] (j : H ⟶ G) [IsMonHom j]
    (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
    {B : Type u} [CommRing B] [Algebra k B] [GrpObj (affine (A := k) B)]
    (q : G ⟶ affine (A := k) B) [IsMonHom q]
    (hff : (NaiveOrthogonal.affineOverHomEquiv B G q).toRingHom.FaithfullyFlat)
    (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G), p ≫ q = 1 →
      ∃ y : X ⟶ H, y ≫ j = p)
    (qbar : RightInvariantAffine.object j ⟶ affine (A := k) B)
    (he : RightInvariantAffine.projection j ≫ qbar = q) : IsIso qbar := by
  letI := RightInvariantAffine.group j hN
  letI : GrpObj (affine (A := k) (RightInvariantAffine.invariants j)) := RightInvariantAffine.group j hN
  letI : IsMonHom (RightInvariantAffine.projection j) := RightInvariantAffine.projection_isMonHom j hN
  letI : IsMonHom (M := G) (N := affine (A := k) ↥(RightInvariantAffine.invariants j))
      (RightInvariantAffine.projection j) := RightInvariantAffine.projection_isMonHom j hN
  have hjq : j ≫ q = 1 := by
    rw [← he, ← Category.assoc, RightInvariantAffine.subgroup_unit, Category.assoc, he]
    exact MonObj.one_comp q
  have hinv : RightInvariantAffine.action j ≫ q = fst G H ≫ q :=
    RightInvariantAffine.invariant_of_group_map j q hjq
  have hq : qbar = RightInvariantAffine.factor j q hinv :=
    RightInvariantAffine.precomposition_injective j
      (he.trans (RightInvariantAffine.factor_triangle j q hinv).symm)
  let φ := RightInvariantAffine.factorAlgebra j q hinv
  have hinj : Function.Injective φ := by
    intro a b hab
    apply hff.injective
    exact congrArg Subtype.val hab
  have hpk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      p ≫ q = 1 → p ≫ RightInvariantAffine.projection j = 1 := by
    intro X p hp
    obtain ⟨y, rfl⟩ := hker X p hp
    rw [Category.assoc, RightInvariantAffine.subgroup_unit, ← Category.assoc, MonObj.comp_one]
    exact MonObj.one_comp _
  have hsurj : Function.Surjective φ :=
    AffineKernelRelation.inclusion_surjective (C := B) (B := ↥(RightInvariantAffine.invariants j))
      q (RightInvariantAffine.projection j) φ (RightInvariantAffine.invariants j).val
      Subtype.val_injective (RightInvariantAffine.factorAlgebra_coordinates j q hinv).symm
      (RightInvariantAffine.projection_coordinates j) hff hpk
  rw [hq]
  exact affineMap_isIso_of_bijective φ ⟨hinj, hsurj⟩

end Generic

section Series

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (q : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom q]

local instance endpointsKernelGroup : GrpObj (GroupSchemeKernel.object q) :=
  GroupSchemeKernel.groupObject q
local instance endpointsKernelHom : IsMonHom (GroupSchemeKernel.inclusion q) :=
  GroupSchemeKernel.inclusion_isMonHom q
local instance endpointsKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion q).left :=
  GroupSchemeKernel.inclusion_closed q

variable {N : ℕ}

local instance endpointsGaGroup : GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k
local instance endpointsUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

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

/-- The last node of series is literally the first depth stage (`series_last`), for ANY
proof of the index bound. -/
theorem last_node (hl : (Unitriangular.Preimage.LeadingGlobal.series f r).length - 1 <
      (Unitriangular.Preimage.LeadingGlobal.series f r).length) :
    Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk _ hl) =
      Unitriangular.Preimage.LeadingGlobal.stage f 0 [] := by
  obtain ⟨pre, hpre⟩ := Unitriangular.Preimage.LeadingGlobal.series_last f r
  have hlen : (Unitriangular.Preimage.LeadingGlobal.series f r).length - 1 = pre.length := by
    simp only [hpre, List.length_append, List.length_singleton]
    omega
  simp [Unitriangular.Preimage.LeadingGlobal.node, hpre, hlen]

/-- **First endpoint.** For series `f N` with closed `f`, `p_0 : G ⟶ Q_0` is an isomorphism,
for ANY proof `h0`: the node is the terminal depth stage, whose points are all trivial. -/
theorem first_projection_isIso [IsClosedImmersion f.left]
    (h0 : 0 < (Unitriangular.Preimage.LeadingGlobal.series f N).length) :
    IsIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q)) := by
  letI : Mono f := Over.mono_of_mono_left _
  apply projection_isIso_of_trivial
  intro X x
  have key : ∀ A : WholeCharacterIntersection.Stage (GroupSchemeKernel.object q),
      A = Unitriangular.Preimage.LeadingGlobal.stage f N [] →
      ∀ x : X ⟶ A.object, x ≫ (A.inclusion ≫ GroupSchemeKernel.inclusion q) = 1 := by
    rintro A rfl x
    letI := (Unitriangular.Preimage.LeadingGlobal.stage f N []).group
    letI := (Unitriangular.Preimage.LeadingGlobal.stage f N []).isMonHom
    letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion
        (Unitriangular.Preimage.LeadingGlobal.stage f N []) ≫ GroupSchemeKernel.inclusion q) :=
      CategoryTheory.instIsMonHomComp _ _
    have h1 := (Unitriangular.Preimage.LeadingGlobal.trivial_iff _).mp
      (TriangularLeadingGlobal.first_trivial q f) X x
    rw [h1]
    exact MonObj.one_comp _
  exact key _ (Unitriangular.Preimage.LeadingGlobal.node_zero f N) x

include ht hf in
/-- **Last endpoint.** For `Flat`/`Surjective` `q` and ANY `r`, the group factor `qb : Q_last ⟶ affine B`
of `q` through `p_last` exists and is an isomorphism. The last node is the first depth stage, which
receives every point of the kernel of `q` (`whole_endpoint`). -/
theorem last_factor_isIso [Flat q.left] [Surjective q.left]
    (hl : (Unitriangular.Preimage.LeadingGlobal.series f r).length - 1 <
      (Unitriangular.Preimage.LeadingGlobal.series f r).length) :
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).group
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).isMonHom
      letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).closed
      letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
      letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left := by
        change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
        infer_instance
      letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left
      letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl))
      letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl))
      ∃ qb : RightInvariantAffine.object (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) ⟶ AffineEtaleReduction.affine (A := k) B,
      IsMonHom qb ∧ RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) ≫ qb = q ∧ IsIso qb := by
  try dsimp only
  letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).group
  letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).isMonHom
  letI := (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).closed
  letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left := by
    change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q).left
  letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl))
  letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl))
  letI : IsAffine (AffineEtaleReduction.affine (A := k) B).left := inferInstanceAs (IsAffine (Spec _))
  have hjq : (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) ≫ q = 1 := by
    rw [Category.assoc, GroupSchemeKernel.inclusion_identity]
    exact MonObj.comp_one _
  obtain ⟨qb, hqb, -⟩ := RightInvariantAffine.existsUnique_group_map_factor
    (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q) q hjq
  have hmon : IsMonHom qb := RightInvariantAffine.scheme_factor_isMonHom
    (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q)
    (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r
      (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) q qb hqb
  refine ⟨qb, hmon, hqb, ?_⟩
  refine quotient_isIso_of_kernel
    (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f r (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) ≫ GroupSchemeKernel.inclusion q)
    (TriangularLeadingGlobal.node_normal q b c ρ ht f hf r
      (Fin.mk ((Unitriangular.Preimage.LeadingGlobal.series f r).length - 1) hl)) q
    (InjectiveFieldCoordinates.faithfullyFlat q inferInstance inferInstance) ?_ qb hqb
  intro X p hp
  have key : ∀ A : WholeCharacterIntersection.Stage (GroupSchemeKernel.object q),
      A = Unitriangular.Preimage.LeadingGlobal.stage f 0 [] →
      ∃ y : X ⟶ A.object, y ≫ (A.inclusion ≫ GroupSchemeKernel.inclusion q) = p := by
    rintro A rfl
    obtain ⟨y, hy, -⟩ := TriangularLeadingGlobal.whole_endpoint q f X (GroupSchemeKernel.lift q p hp)
    exact ⟨y, by rw [← Category.assoc, hy, GroupSchemeKernel.lift_inclusion]⟩
  exact key _ (last_node (q := q) (f := f) (r := r) hl)

include ht hf in
/-- **Torus section** (characteristic two). With closed `f` and `Flat`/`Surjective` `q`, every monomorphic
group map `t : D(X) ⟶ affine B` (`D(X)` with its GIVEN group and `hΔ`) has a monomorphic group lift
`σ : D(X) ⟶ G` with `σ ≫ q = t`. Proof: `s := t ≫ qb⁻¹` at the last node of `series f N`;
`series_lift` gives `s'` and `e` with `p_0 ≫ e = p_last`, `s' ≫ e = s`; `σ := s' ≫ p_0⁻¹`. -/
theorem torus_section [IsClosedImmersion f.left] [CharP k 2] [Flat q.left] [Surjective q.left]
    {X : Type u} [CommGroup X] [GrpObj (affine (A := k) (MonoidAlgebra k X))]
    (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
      Bialgebra.comulAlgHom k (MonoidAlgebra k X))
    (t : affine (A := k) (MonoidAlgebra k X) ⟶ AffineEtaleReduction.affine (A := k) B)
    [IsMonHom t] [Mono t] :
    ∃ σ : affine (A := k) (MonoidAlgebra k X) ⟶ G, IsMonHom σ ∧ Mono σ ∧ σ ≫ q = t := by
  have h0 : 0 < (Unitriangular.Preimage.LeadingGlobal.series f N).length :=
    Unitriangular.Preimage.LeadingGlobal.series_nonempty f N
  have hl : (Unitriangular.Preimage.LeadingGlobal.series f N).length - 1 <
      (Unitriangular.Preimage.LeadingGlobal.series f N).length := by omega
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)).group
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)).isMonHom
  letI := (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)).closed
  letI : IsMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left := by
    change IsClosedImmersion ((Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)).inclusion.left ≫ (GroupSchemeKernel.inclusion q).left)
    infer_instance
  letI : IsAffine (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)).object.left := isAffine_of_isAffineHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q).left
  letI := RightInvariantAffine.group (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk 0 h0))
  letI := RightInvariantAffine.projection_isMonHom (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) (TriangularLeadingGlobal.node_normal q b c ρ ht f hf N (Fin.mk 0 h0))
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
  obtain ⟨qb, hqb, hpq, hiso⟩ := last_factor_isIso (q := q) (f := f) (b := b) (c := c) (ρ := ρ)
    (ht := ht) (hf := hf) (r := N) hl
  haveI := hqb
  haveI := hiso
  haveI : IsMonHom (asIso qb).inv := CategoryTheory.instIsMonHomInvOfHom (asIso qb)
  -- The torus in the last quotient.
  let s := t ≫ (asIso qb).inv
  haveI : IsMonHom s := CategoryTheory.instIsMonHomComp _ _
  haveI : Mono s := mono_comp _ _
  obtain ⟨s', hs', hsm, e, he, hpe, hse⟩ :=
    SeriesTorusLift.series_lift (q := q) (f := f) (b := b) (c := c) (ρ := ρ) (ht := ht) (hf := hf)
      (r := N) hΔ h0 _ hl s
  haveI := hs'
  haveI := hsm
  haveI := first_projection_isIso (q := q) (f := f) h0
  haveI : IsMonHom (asIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q))).inv :=
    CategoryTheory.instIsMonHomInvOfHom
      (asIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q)))
  refine ⟨s' ≫ (asIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q))).inv,
    CategoryTheory.instIsMonHomComp _ _, mono_comp _ _, ?_⟩
  calc (s' ≫ (asIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q))).inv) ≫ q
      = (s' ≫ (asIso (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q))).inv) ≫
          (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q) ≫ e ≫ qb) := by
        rw [← Category.assoc (RightInvariantAffine.projection (WholeCharacterIntersection.Stage.inclusion (Unitriangular.Preimage.LeadingGlobal.node f N (Fin.mk 0 h0)) ≫ GroupSchemeKernel.inclusion q)) e qb, hpe, hpq]
    _ = s' ≫ e ≫ qb := by
        simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id_assoc]
    _ = t := by
        rw [← Category.assoc, hse]
        show (t ≫ (asIso qb).inv) ≫ qb = t
        rw [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]

end Series

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SeriesEndpoints
