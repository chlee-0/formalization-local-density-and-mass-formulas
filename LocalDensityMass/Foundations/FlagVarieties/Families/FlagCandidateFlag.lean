import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertInvariantSlice

/-! Complete invariant flags for every source Candidate in the same
Chevalley carrier. The chosen Borel and representation are unchanged. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Equality of extracted field subspaces detects whole stage classifiers. -/
theorem rationalFamily_classifier_eq_of_subspace
    (b : Basis (I ⊕ J) k V)
    (F G : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k))
    (h : rationalFamilySubspace b F = rationalFamilySubspace b G) :
    nativeQuotientFamilyClassifier b F = nativeQuotientFamilyClassifier b G := by
  let c := rationalChart (nativeQuotientFamilyClassifier b F)
  let d := rationalChart (nativeQuotientFamilyClassifier b G)
  exact c.2.property.symm.trans ((rationalChart_eq_of_graph c.1 d.1 c.2.val d.2.val h).trans d.2.property)

omit [DecidableEq I] [DecidableEq J] in
/-- A literal zero graph normalizes to the entire left-coordinate subspace. -/
theorem rationalGraphSubspace_zero (c : Basis (I ⊕ J) k V) :
    rationalGraphSubspace c 0 = leftSpace c := by
  rw [rationalGraphSubspace,scalarGraph_zero]
  apply le_antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using (leftSpace c).add_mem hx hy
    | tmul a v =>
      simpa only [AlgebraTensorModule.lTensor_tmul,Submodule.coe_subtype,LinearEquiv.coe_coe,TensorProduct.lid_tmul] using
        (leftSpace c).smul_mem a v.property
  · intro x hx
    exact ⟨1 ⊗ₜ[k] x,⟨1 ⊗ₜ[k] (⟨x,hx⟩ : leftSpace c),by simp⟩,by simp⟩
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SchubertNormalization
variable {R : Type u} [CommRing R] {N : ℕ}

/-- The identity matrix has zero normalized graph coefficients at every cutoff. -/
theorem normalized_one (a : ℕ) : normalized (1 : Matrix (Fin N) (Fin N) R) a = 0 := by
  have ht : tail (1 : Matrix (Fin N) (Fin N) R) a = 0 := by
    ext i j
    have hn : i.val ≠ j.val := by intro h; have hi := i.property; have hj := j.property; rw [h] at hi; omega
    simp [tail,hn]
  rw [normalized,ht,Matrix.zero_mul]
end LocalDensityMass.SchubertNormalization

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {d : ℕ} (b : Basis (Fin d) k V) (r : Representation G b)

/-- Whole stable coaction gives equality under the invertible field action. -/
theorem stable_field_map (W : Submodule k V)
    (hW : CoactionInvariants.Stable (coaction G b r) W)
    (p : AffineEtaleReduction.affine (A := k) k ⟶ G) :
    W.map (fieldAction G b r p).toLinearMap = W := by
  have hf (q : AffineEtaleReduction.affine (A := k) k ⟶ G) (v : V) (hv : v ∈ W) :
      fieldOperators G b r q v ∈ W := by
    let : Module.Finite k V := Module.Finite.of_basis b
    have h := subspaceOperators_intertwine G b r W hW k q (1 ⊗ₜ[k] (⟨v,hv⟩ : W))
    have hn (z : k ⊗[k] W) :
        (TensorProduct.lid k V) (AlgebraTensorModule.lTensor k k W.subtype z) =
          W.subtype ((TensorProduct.lid k W) z) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul a w => simp only [AlgebraTensorModule.lTensor_tmul,TensorProduct.lid_tmul,map_smul]
    have he := congrArg (TensorProduct.lid k V) h
    rw [hn,AlgebraTensorModule.lTensor_tmul,fieldOperators_tmul,TensorProduct.lid_tmul,one_smul] at he
    exact he ▸ ((TensorProduct.lid k W) (subspaceOperators G b r W hW k q (1 ⊗ₜ[k] (⟨v,hv⟩ : W)))).property
  apply (linearEquiv_subspace_map_eq_iff W _).mpr
  exact ⟨hf p,hf p⁻¹⟩
omit [IsAffine G.left] in
/-- Restriction retains the invertible field operator. -/
theorem restrictRepresentation_fieldAction
    {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
    (j : H ⟶ G) [IsMonHom j]
    (p : AffineEtaleReduction.affine (A := k) k ⟶ H) :
    fieldAction H b (restrictRepresentation b r j) p = fieldAction G b r (p ≫ j) := by
  ext v
  change (TensorProduct.lid k V) (operators H b (restrictRepresentation b r j) k p (1 ⊗ₜ[k] v)) =
    (TensorProduct.lid k V) (operators G b r k (p ≫ j) (1 ⊗ₜ[k] v))
  rw [restrictRepresentation_operators]

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.BorelSubgroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [LocallyOfFiniteType G.hom] (M : Candidate G)
  {d : ℕ} (b : Basis (Fin d) k V) (r : SchemeLinear.Representation G b)

/-- Every Candidate supplies its whole-coaction character flag. -/
theorem candidate_character_flag :
    CoactionInvariants.hasCharacterFlag
      (SchemeLinear.coaction M.object b (SchemeLinear.restrictRepresentation b r M.inclusion)) ⊥ := by
  let : LocallyOfFiniteType M.object.hom := by rw [← M.inclusion.w]; infer_instance
  let : Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ M.object) := M.series.points _
  exact SchemeLinear.solvable_character_flag M.object b _

/-- An adapted basis makes every coordinate prefix whole-coaction stable,
including zero, full rank and the zero-dimensional carrier. -/
theorem candidate_prefix_basis :
    ∃ N : ℕ, ∃ e : Basis (Fin N) k V, ∀ a : Fin (N+1),
      CoactionInvariants.Stable
        (SchemeLinear.coaction M.object b (SchemeLinear.restrictRepresentation b r M.inclusion))
        (SchubertPrefix.space e a.val) := by
  let : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨s,hs,hh,hl,hstable⟩ := candidate_character_flag G M b r
  obtain ⟨N,e,he⟩ := CompleteFlagBasis.basis_of_flag s (CompleteFlagBasis.chain_of_character _ _ hs) hh hl
  refine ⟨N,e,?_⟩
  intro a
  by_cases ha : a.val = 0
  · rw [ha,SchubertPrefix.space_zero]
    exact bot_le
  · have hmem := he ⟨a.val-1,by omega⟩
    have hn : a.val-1+1 = a.val := by omega
    simpa only [hn,SchubertPrefix.space] using hstable _ hmem

omit [IsAlgClosed k] [LocallyOfFiniteType G.hom] in
/-- Whole stability gives forward AND inverse equations over every
coefficient algebra, including zero and nonreduced rings. -/
theorem candidate_prefix_scalar_preserved {N : ℕ} (e : Basis (Fin N) k V)
    (he : ∀ a : Fin (N+1), CoactionInvariants.Stable
      (SchemeLinear.coaction M.object b (SchemeLinear.restrictRepresentation b r M.inclusion))
      (SchubertPrefix.space e a.val))
    (a : Fin (N+1)) (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ M.object) (dir : Bool)
    (z : T ⊗[k] V)
    (hz : z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor T T
      (SchubertPrefix.space e a.val).subtype)) :
    SchemeLinear.operators M.object b (SchemeLinear.restrictRepresentation b r M.inclusion) T
      (SchemeLinear.directionPoint M.object p dir) z ∈
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor T T
        (SchubertPrefix.space e a.val).subtype) := by
  apply (SchemeLinear.scalar_annihilators_iff_subspace_preserved M.object b _ _ T p).mp _ dir z hz
  exact fun d v φ => SchemeLinear.stable_scalar_annihilators M.object b _ _ (he a) T p d v φ

end LocalDensityMass.BorelSubgroup

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
open SubspaceGraphChart SchubertChartIndex
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group


local notation "E" => L.quotientFieldIncidenceGroup D m hm K
local notation "b0" => L.quotientFieldBorelLineBasis D m hm K
local notation "r0" => L.quotientFieldBorelLineRepresentation D m hm K

/-- Restrict the Chevalley representation along each Candidate inclusion. -/
def quotientFieldCandidateLineRepresentation (M : BorelSubgroup.Candidate E) :
    SchemeLinear.Representation M.object b0 :=
  SchemeLinear.restrictRepresentation b0 r0 M.inclusion

/-- The same subgroup inclusion retains every scalar operator. -/
theorem quotientFieldCandidateLineRepresentation_operators (M : BorelSubgroup.Candidate E)
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ M.object) :
    SchemeLinear.operators M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M) T p =
      SchemeLinear.operators E b0 r0 T (p ≫ M.inclusion) :=
  SchemeLinear.restrictRepresentation_operators b0 r0 M.inclusion T p

/-- Every source Candidate constructs its complete invariant flag. -/
theorem quotientFieldCandidate_character_flag (M : BorelSubgroup.Candidate E) :
    CoactionInvariants.hasCharacterFlag
      (SchemeLinear.coaction M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M)) ⊥ :=
  BorelSubgroup.candidate_character_flag E M b0 r0

/-- Every source Candidate supplies its prefix basis internally.
No flag, basis or invariance certificate is supplied. -/
theorem quotientFieldCandidate_prefix_basis (M : BorelSubgroup.Candidate E) :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ a : Fin (N+1), CoactionInvariants.Stable
        (SchemeLinear.coaction M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M))
        (SchubertPrefix.space e a.val) :=
  BorelSubgroup.candidate_prefix_basis E M b0 r0


local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K

/-- Extracted stages determine the entire represented field flag. -/
theorem quotientFieldFlag_eq_of_rational_subspaces
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))
    (q r : L.quotientFieldFlagClass D m hm K s (X := P))
    (h : ∀ t, L.quotientFieldFlagRationalSubspace D m hm K s bs q t =
      L.quotientFieldFlagRationalSubspace D m hm K s bs r t) : q = r := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  let e : kTest ≅ P := ConnectedOpenGroupImage.baseIso (k := K)
  have hF : L.quotientFieldFlagClassifier D m hm K s bs
        (L.quotientFieldFlagRationalFamily D m hm K s bs q) =
      L.quotientFieldFlagClassifier D m hm K s bs
        (L.quotientFieldFlagRationalFamily D m hm K s bs r) := by
    apply L.quotientFieldFlag_hom_ext D m hm K s
    intro t
    rw [L.quotientFieldFlagClassifier_stage,L.quotientFieldFlagClassifier_stage]
    exact rationalFamily_classifier_eq_of_subspace (bs t) _ _ (h t)
  have he : e.hom = toUnit kTest := Subsingleton.elim _ _
  apply (cancel_epi e.hom).mp
  exact (congrArg (fun z => z ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) he).trans
    ((L.quotientFieldFlagRationalFamily_classifier D m hm K s bs q).symm.trans
      (hF.trans ((L.quotientFieldFlagRationalFamily_classifier D m hm K s bs r).trans
        (congrArg (fun z => z ≫ L.quotientFieldFlagClassEquiv D m hm K s bs r) he.symm))))

/-- ANY carrier basis gives a point of same Z.
Every extracted stage is its prefix at that rank. -/
theorem quotientFieldFlag_exists_prefix_subspaces
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))
    (hs : s.Pairwise (· ≤ ·))
    {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := P),
      ∀ t, L.quotientFieldFlagRationalSubspace D m hm K s bs q t =
        SchubertPrefix.space e (finrank K (s.get t)) := by
  have hup : ∀ i j : Fin N, i < j → (1 : Matrix (Fin N) (Fin N) K) i j = 0 := by
    intro i j hij; simp [ne_of_lt hij]
  have hd : ∀ i : Fin N, (1 : Matrix (Fin N) (Fin N) K) i i = 1 := by intro i; simp
  let f := L.quotientFieldSchubertMovingFlag D m hm K e K (Equiv.refl _) 1 s hs hup hd
  let a : kTest ≅ P := ConnectedOpenGroupImage.baseIso (k := K)
  let q := (L.quotientFieldFlagClassEquiv D m hm K s bs).symm (a.inv ≫ f)
  have hq : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q = f := by
    rw [show toUnit kTest = a.hom from Subsingleton.elim _ _]
    change a.hom ≫ (L.quotientFieldFlagClassEquiv D m hm K s bs)
      ((L.quotientFieldFlagClassEquiv D m hm K s bs).symm (a.inv ≫ f)) = f
    rw [Equiv.apply_symm_apply,← Category.assoc,a.hom_inv_id,Category.id_comp]
  refine ⟨q,?_⟩
  intro t
  let F0 := (L.quotientFieldFlagRationalFamily D m hm K s bs q).val t
  have hp : SchubertChartIndex.ownRankPoint K e (s.get t) 1 ≫
      basisGluedChartOver (SchubertChartIndex.ownRankBasis e (Equiv.refl _) (s.get t)) =
        nativeQuotientFamilyClassifier (bs t) F0 := by
    rw [← L.quotientFieldFlagClassifier_stage,
      L.quotientFieldFlagRationalFamily_classifier,hq]
    change _ = (L.quotientFieldSchubertMovingFlag D m hm K e K (Equiv.refl _) 1 s hs hup hd) ≫ _
    rw [L.quotientFieldSchubertMovingFlag_projection,SchubertChartIndex.ownRankFamily_classifier]
  change rationalFamilySubspace (bs t) F0 = _
  rw [rationalFamilySubspace_of_chart (bs t) _ F0 _ hp,
    SchubertFieldCover.ownRankPoint_graph,SchubertNormalization.normalized_one,
    rationalGraphSubspace_zero]
  change leftSpace (SchubertPrefix.basis (e.reindex (Equiv.refl _).symm) _) = _
  simpa using SchubertPrefix.leftSpace_basis (e.reindex (Equiv.refl _).symm) (finrank K (s.get t))

/-- Every source Candidate has a rational fixed flag in the ordered profile. The Candidate supplies its invariant prefix basis internally. -/
theorem quotientFieldCandidate_flag_rational_fixed
    (M : BorelSubgroup.Candidate E)
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))
    (hs : s.Pairwise (· ≤ ·)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := P),
      ∀ a : P ⟶ M.object,
        L.quotientFieldFlagClassTransform D m hm K s bs false (a ≫ M.inclusion) q = q := by
  obtain ⟨N,e,he⟩ := L.quotientFieldCandidate_prefix_basis D m hm K M
  let : Module.Finite K (L.quotientFieldBorelLineIndex D m hm K → K) := Module.Finite.of_basis e
  obtain ⟨q,hq⟩ := L.quotientFieldFlag_exists_prefix_subspaces D m hm K s bs hs e
  refine ⟨q,?_⟩
  intro a
  apply L.quotientFieldFlag_eq_of_rational_subspaces D m hm K s bs
  intro t
  rw [← L.quotientFieldFlagRationalSubspace_field_transform,hq]
  have hn : finrank K (L.quotientFieldBorelLineIndex D m hm K → K) = N := by
    exact (finrank_eq_card_basis e).trans (Fintype.card_fin N)
  have ht : finrank K (s.get t) < N+1 := by have := Submodule.finrank_le (s.get t); omega
  have h := SchemeLinear.stable_field_map M.object b0
    (L.quotientFieldCandidateLineRepresentation D m hm K M)
    (SchubertPrefix.space e (finrank K (s.get t))) (he ⟨_,ht⟩) (toUnit kTest ≫ a)
  rw [quotientFieldCandidateLineRepresentation,SchemeLinear.restrictRepresentation_fieldAction] at h
  have ha := Category.assoc (toUnit kTest) a M.inclusion
  exact (congrArg (fun p : kTest ⟶ E =>
    (SchubertPrefix.space e (finrank K (s.get t))).map (SchemeLinear.fieldAction E b0 r0 p).toLinearMap) ha).symm.trans h

/-- The reduced Candidate source promotes rational fixedness to whole
regular fixedness. The stabilizer and ambient object are unchanged. -/
theorem quotientFieldCandidate_flag_whole_fixed
    (M : BorelSubgroup.Candidate E)
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))
    (hs : s.Pairwise (· ≤ ·)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := P),
      (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion ≫
        L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit M.object ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  let C := L.quotientFieldCandidateInAmbientConnected D m hm K M
  let : IsIntegral M.object.left := BorelSubgroup.integral E M
  let : IsReduced C.object.left := inferInstanceAs (IsReduced M.object.left)
  let : LocallyOfFiniteType C.object.hom := by
    change LocallyOfFiniteType M.object.hom
    rw [← M.inclusion.w]
    infer_instance
  obtain ⟨q,hq⟩ := L.quotientFieldCandidate_flag_rational_fixed D m hm K M s bs hs
  refine ⟨q,(L.quotientFieldFlag_whole_fixed_iff_rational D m hm K s bs q
    (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion).mpr ?_⟩
  intro a
  rw [L.quotientFieldFlagOrbit_all_tests]
  have ht := L.quotientFieldCandidateInAmbientConnected_triangle D m hm K M
  have ha : (a ≫ (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion) ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K = a ≫ M.inclusion :=
    (Category.assoc _ _ _).trans (congrArg (fun z => a ≫ z) ht)
  rw [ha,show toUnit P = 𝟙 P from Subsingleton.elim _ _,Category.id_comp]
  exact (L.quotientFieldFlagClassTransform_fixed_iff D m hm K s bs false _ q).mp (hq a)

/-- Every Candidate has a whole closed factor into a stabilizer
in same Z, with both ambient inclusion triangles. -/
theorem quotientFieldCandidate_stabilizer_factor
    (M : BorelSubgroup.Candidate E)
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))
    (hs : s.Pairwise (· ≤ ·)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := P),
      ∃ f : M.object ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
        f ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q =
          (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion ∧
        (f ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) ≫
          L.quotientFieldAmbientConnectedInclusion D m hm K = M.inclusion ∧
        IsClosedImmersion f.left := by
  obtain ⟨q,hq⟩ := L.quotientFieldCandidate_flag_whole_fixed D m hm K M s bs hs
  obtain ⟨f0,hf0,_⟩ := (L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q
    (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion).mpr hq
  let f : M.object ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q := f0
  have hf : f ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q =
      (L.quotientFieldCandidateInAmbientConnected D m hm K M).inclusion := hf0
  have ht := L.quotientFieldCandidateInAmbientConnected_triangle D m hm K M
  have hfE : f ≫ (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K) = M.inclusion :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) hf).trans ht)
  have hc : IsClosedImmersion (f.left ≫
      (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K).left) :=
    (congrArg (fun z : M.object ⟶ E => IsClosedImmersion z.left) hfE).mpr M.closed
  let := hc
  let := L.quotientFieldFlagStabilizer_closed D m hm K s bs q
  let := L.quotientFieldAmbientConnectedInclusion_closed D m hm K
  let : IsClosedImmersion (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K).left := by
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  exact ⟨q,f,hf,(Category.assoc _ _ _).trans hfE,
    IsClosedImmersion.of_comp_isClosedImmersion f.left
      (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q ≫
        L.quotientFieldAmbientConnectedInclusion D m hm K).left⟩

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))

include bs0

/-- The same chosen Borel bounds every source Candidate.
Its stabilizer bound is used only after constructing a whole closed factor. -/
theorem quotientFieldBorel_maximum_dimension :
    ∀ M : BorelSubgroup.Candidate E,
      topologicalKrullDim M.object.left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left := by
  intro M
  obtain ⟨q,f,_,_,hc⟩ := L.quotientFieldCandidate_stabilizer_factor D m hm K M _ bs0
    (L.quotientFieldBorelFlag_ordered D m hm K)
  let := hc
  have hd := f.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  exact hd.trans ((L.quotientFieldBorelFlag_bound_and_closed D m hm K bs0).1 q)

/-- The same Borel maximum also holds for every Candidate in the same connected ambient H. -/
theorem quotientFieldBorelInAmbientConnected_maximum_dimension :
    ∀ M : BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K),
      topologicalKrullDim M.object.left ≤
        topologicalKrullDim (L.quotientFieldBorelInAmbientConnected D m hm K).object.left :=
  (L.quotientFieldBorelInAmbientConnected_maximum_iff D m hm K).mpr
    (L.quotientFieldBorel_maximum_dimension D m hm K bs0)

end LocalDensityMass.BasedLattice
