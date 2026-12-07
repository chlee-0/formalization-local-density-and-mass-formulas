import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacy
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerSolvableExit

/-! # The stabilizer component is a conjugate of the Borel (background for Milne 17.61(a))

Over an algebraically closed
`k` (any characteristic), for a smooth geometrically connected `G` with a Borel `B` whose `k`-points are
nilpotent, a nonzero Hopf ideal `D` with a conjugate below every Borel candidate (the closed-orbit witnesses data: `D` the full
line stabilizer of a closed projective orbit), and the strict-dimension induction hypothesis of dimension induction':

* `isNilpotent_of_conj` (group theory): nilpotence passes to a conjugate subgroup.
* `kPoints_isNilpotent_conjugate`: nilpotent `k`-points of `G ⧸ B` give nilpotent `k`-points of
  `G ⧸ B.conjugate g` (TauCeti `pointConjugation_mem_conjugate_iff`, `quotientPointsHom_injective`).
* `stabilizerComponent G D := (vanishingIdeal D(k)).identityComponent`, i.e. `P = (D_red)°`, and
  `stabilizerComponent_spec`: `P ≠ ⊥`, smooth, geometrically connected, and below a conjugate of EVERY Borel
  Follows the argument of `TauCeti.HopfIdeal.exists_proper_smooth_connected_of_not_isSolvable`
  (private upstream, TauCeti, Apache-2.0).
* `quotient_kPoints_isNilpotent`: for `P ≤ B₁`, nilpotent `k`-points of `G ⧸ B₁` give those of
  `(G ⧸ P) ⧸ B₁.map`.
* `stabilizerComponent_eq_conjugate` (endpoint): `P = B.conjugate g` for some `k`-point `g`, as WHOLE Hopf
  ideals (the induction hypothesis applied to `G ⧸ P`, of strictly smaller Krull dimension; Borel maximality).

The induction hypothesis is an explicit premise (it is supplied by dimension induction' inside the induction). -/

noncomputable section

open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.HopfIdeal TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StabilizerBorel

open NilpotentBorelInduction CentralizerSolvableExit

universe u

/-- Nilpotence passes to a conjugate subgroup. -/
theorem isNilpotent_of_conj {P : Type*} [Group P] {S S' : Subgroup P} (a : P)
    (h : ∀ x, a * x * a⁻¹ ∈ S' ↔ x ∈ S) (hS : Group.IsNilpotent S) : Group.IsNilpotent S' := by
  have heq : S.map (MulAut.conj a).toMonoidHom = S' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mpr hx
    · intro hy
      refine ⟨a⁻¹ * y * a, (h _).mp ?_, ?_⟩
      · simpa [mul_assoc] using hy
      · simp [MulAut.conj_apply, mul_assoc]
  have := hS
  have hmap : Group.IsNilpotent (S.map (MulAut.conj a).toMonoidHom) :=
    Group.nilpotent_of_surjective ((MulAut.conj a).toMonoidHom.subgroupMap S)
      ((MulAut.conj a).toMonoidHom.subgroupMap_surjective S)
  exact Group.nilpotent_of_mulEquiv (MulEquiv.subgroupCongr heq)

/-- Dimension arithmetic: `a + 1 ≤ b` with `a` finite gives `a < b`. -/
theorem lt_of_add_one_le' {a b : WithBot ℕ∞} (h : a + 1 ≤ b) (ha : a ≠ ⊤) (ha' : a ≠ ⊥) : a < b := by
  obtain ⟨a', rfl⟩ := WithBot.ne_bot_iff_exists.mp ha'
  have ha'' : a' ≠ ⊤ := by intro h'; apply ha; rw [h']; rfl
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha''
  refine lt_of_lt_of_le ?_ h
  rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe, ← ENat.natCast_one,
    ← ENat.natCast_add, ENat.natCast_lt_natCast]
  omega

variable {k : Type u} [Field k]

/-- The `k`-points of `G ⧸ J` are the subgroup of `J`-points of `G`. -/
noncomputable def kPointsEquiv (H : _root_.CommHopfAlgCat.{u} k) (J : HopfIdeal k H) :
    kPoints (_root_.CommHopfAlgCat.quotient H J) ≃*
      CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k) :=
  MonoidHom.ofInjective (f := (CommHopfAlgCat.quotientPointsHom H J (CommAlgCat.of k k)).hom)
    (CommHopfAlgCat.quotientPointsHom_injective H J (CommAlgCat.of k k))

/-- **Nilpotence passes to a conjugate Borel**: nilpotent `k`-points of `H ⧸ B` give nilpotent `k`-points of
`H ⧸ B.conjugate g`. -/
theorem kPoints_isNilpotent_conjugate (H : _root_.CommHopfAlgCat.{u} k) {B : HopfIdeal k H}
    (g : WithConv (H →ₐ[k] k)) (h : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient H B))) :
    Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient H (B.conjugate g))) := by
  have := h
  have hS : Group.IsNilpotent (CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) :=
    Group.nilpotent_of_mulEquiv (kPointsEquiv H B)
  have hS' : Group.IsNilpotent
      (CommHopfAlgCat.quotientPointsSubgroup H (B.conjugate g) (CommAlgCat.of k k)) :=
    isNilpotent_of_conj (AlgHom.mapValue (H := H) (Algebra.ofId k (CommAlgCat.of k k)) g)
      (fun x ↦ CommHopfAlgCat.pointConjugation_mem_conjugate_iff B g (CommAlgCat.of k k) x) hS
  exact Group.nilpotent_of_mulEquiv (kPointsEquiv H (B.conjugate g)).symm

variable [IsAlgClosed k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- `P = (D_red)°`: the identity component of the vanishing ideal of the `k`-points of `D`. -/
noncomputable abbrev stabilizerComponent (D : HopfIdeal k G) : HopfIdeal k G :=
  (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))).identityComponent

/-- `P = (D_red)°` is proper, smooth, connected and below a conjugate of every Borel. -/
theorem stabilizerComponent_spec {D : HopfIdeal k G} (hD : D ≠ ⊥)
    (hcontain : ∀ J : HopfIdeal k G, IsBorelCandidate k G J →
      ∃ g : WithConv (G →ₐ[k] k), D.conjugate g ≤ J) :
    stabilizerComponent G D ≠ ⊥ ∧
      Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G (stabilizerComponent G D)) ∧
      geometricallyConnectedCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.quotient G (stabilizerComponent G D)).obj ∧
      ∀ B : HopfIdeal k G, IsBorelOverAlgClosed k G B →
        ∃ g : WithConv (G →ₐ[k] k), stabilizerComponent G D ≤ B.conjugate g := by
  let S := CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)
  let N := vanishingIdeal S
  have hDN : D ≤ N := (le_vanishingIdeal_iff S D).mpr le_rfl
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G N) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k _)
  refine ⟨?_, N.smooth_identityComponent, N.geometricallyConnected_identityComponent, ?_⟩
  · intro hP
    exact hD (le_bot_iff.mp (hP ▸ hDN.trans N.le_identityComponent))
  · intro B hB
    obtain ⟨g, hg⟩ := hcontain B ((isBorelOverAlgClosed_iff _ _ _).mp hB).2.prop
    have hBg := hB.conjugate g⁻¹
    have hDB : D ≤ B.conjugate g⁻¹ := by
      simpa using conjugate_mono g⁻¹ hg
    let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G (B.conjugate g⁻¹)) :=
      (smoothCommHopfAlgProperty_iff _).mp
        ((isBorelOverAlgClosed_iff _ _ _).mp hBg).2.prop.smooth
    let _ : IsReduced (FiniteTypeCommHopfAlgCat.quotient G (B.conjugate g⁻¹)) :=
      isReduced_of_smooth k _
    have hNB : N ≤ B.conjugate g⁻¹ :=
      le_of_quotientPointsSubgroup_le (K := k)
        ((CommHopfAlgCat.quotientPointsSubgroup_antitone G.obj (CommAlgCat.of k k) hDB).trans
          ((le_vanishingIdeal_iff S N).mp le_rfl))
    exact ⟨g⁻¹, identityComponent_le_of_le hNB
      ((isBorelOverAlgClosed_iff _ _ _).mp hBg).2.prop.geometricallyConnected⟩


/-- For `P ≤ B₁`, nilpotent `k`-points of `G ⧸ B₁` give nilpotent `k`-points of the Borel `B₁.map` of `G ⧸ P`. -/
theorem quotient_kPoints_isNilpotent {P B₁ : HopfIdeal k G} (hPB : P ≤ B₁)
    (h : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B₁))) :
    Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G P).obj (B₁.map (Bialgebra.Quotient.mkBialgHom P.toIdeal)))) := by
  have hp : Function.Surjective
      (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G P)) :=
    CommHopfAlgCat.mkQuotient_surjective G.obj P
  have heq : (B₁.map (Bialgebra.Quotient.mkBialgHom P.toIdeal)).comapOfSurjective
      (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G P)) hp = B₁ :=
    comapOfSurjective_map_mkBialgHom hPB
  exact kPoints_isNilpotent_of_iso
    (eqToIso (congrArg (_root_.CommHopfAlgCat.quotient G.obj) heq.symm) ≪≫
      CommHopfAlgCat.Hom.quotientIsoOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient G P).hom hp
        (B₁.map (Bialgebra.Quotient.mkBialgHom P.toIdeal))) h

/-- **The stabilizer component is a conjugate of the Borel** (whole Hopf ideals), from the strict-dimension
induction hypothesis. -/
theorem stabilizerComponent_eq_conjugate (hs : smoothCommHopfAlgProperty k G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty k G.obj) {B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (hIH : ∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} k), smoothCommHopfAlgProperty k G'.obj →
      geometricallyConnectedCommHopfAlgProperty k G'.obj →
      ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal k G'.obj,
      HopfIdeal.IsBorelOverAlgClosed k G' B' →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
      geometricallySolvablePointsCommHopfAlgProperty k G'.obj)
    {D : HopfIdeal k G} (hD : D ≠ ⊥)
    (hcontain : ∀ J : HopfIdeal k G, IsBorelCandidate k G J →
      ∃ g : WithConv (G →ₐ[k] k), D.conjugate g ≤ J) :
    ∃ g : WithConv (G →ₐ[k] k), stabilizerComponent G D = B.conjugate g := by
  obtain ⟨hP, hPs, hPc, hPB⟩ := stabilizerComponent_spec G hD hcontain
  obtain ⟨g, hg⟩ := hPB B hB
  have hB₁ := hB.conjugate g
  have hB' := isBorelOverAlgClosed_map_of_le hB₁ hg
  have hnil' := quotient_kPoints_isNilpotent G hg (kPoints_isNilpotent_conjugate G.obj g hnil)
  haveI : Algebra.FiniteType k G.obj := G.property
  haveI : Algebra.Smooth k G.obj := hs
  haveI : IsReduced G.obj := isReduced_of_smooth k G.obj
  have hdim := ringKrullDim_quotient_add_one_le (stabilizerComponent G D) hc hP
  have hfin : FiniteRingKrullDim (G.obj ⧸ (stabilizerComponent G D).toIdeal) :=
    NilpotentBorelInduction.finiteRingKrullDim_obj
      (FiniteTypeCommHopfAlgCat.quotient G (stabilizerComponent G D))
  haveI := hfin
  have hlt : ringKrullDim (FiniteTypeCommHopfAlgCat.quotient G (stabilizerComponent G D)).obj <
      ringKrullDim G.obj :=
    lt_of_add_one_le' hdim ringKrullDim_ne_top ringKrullDim_ne_bot
  have hsolv := hIH (FiniteTypeCommHopfAlgCat.quotient G (stabilizerComponent G D))
    ((smoothCommHopfAlgProperty_iff _).mpr hPs) hPc hlt _ hB' hnil'
  have hcand : IsBorelCandidate k G (stabilizerComponent G D) :=
    (isBorelCandidate_iff k G _).mpr ⟨(smoothCommHopfAlgProperty_iff _).mpr hPs, hPc, hsolv⟩
  exact ⟨g, le_antisymm hg (((isBorelOverAlgClosed_iff _ _ _).mp hB₁).2.le_of_le hcand hg)⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StabilizerBorel
