import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertNormalization
import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagStabilizer
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertQuotient

/-! Whole incidence among the normalized moving column stages.
The pivot-open and affine flag-cell identification are not asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertStageIncidence
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertNormalization SubspaceGraphChart
variable {R : Type u} [CommRing R] {n : ℕ} {b c d : ℕ}

/-- Literal zero extension from the earlier column labels to the later labels. -/
def columnInclusion (h : b ≤ c) :
    (SchubertPivot.column (n := n) b → R) →ₗ[R] (SchubertPivot.column (n := n) c → R) :=
  (Pi.basisFun R (SchubertPivot.column (n := n) b)).constr R
    (fun i => Pi.single ⟨i.val,lt_of_lt_of_le i.property h⟩ 1)

/-- Each basis vector keeps exactly its column label. -/
theorem columnInclusion_single (h : b ≤ c) (i : SchubertPivot.column (n := n) b) :
    columnInclusion (R := R) h (Pi.single i 1) =
      Pi.single ⟨i.val,lt_of_lt_of_le i.property h⟩ 1 := by
  have he := (Pi.basisFun R (SchubertPivot.column (n := n) b)).constr_basis
    (M' := SchubertPivot.column (n := n) c → R) R
    (fun j => Pi.single ⟨j.val,lt_of_lt_of_le j.property h⟩ 1) i
  simpa only [columnInclusion,Pi.basisFun_apply] using he

/-- Column extensions compose over the same labels. -/
theorem columnInclusion_comp (h : b ≤ c) (g : c ≤ d) :
    (columnInclusion (R := R) (n := n) g).comp (columnInclusion h) = columnInclusion (h.trans g) := by
  apply (Pi.basisFun R (SchubertPivot.column (n := n) b)).ext
  intro i
  simp only [LinearMap.comp_apply,Pi.basisFun_apply,columnInclusion_single]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (e : Basis (Fin n) k V) (T : Type u) [CommRing T] [Algebra k T]

/-- The same raw column frame factors through every later stage, for every matrix. -/
theorem frame_factor (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (h : b ≤ c) :
    (SchubertPrefix.frameMap e T w L c).comp (columnInclusion h) =
      SchubertPrefix.frameMap e T w L b := by
  apply (Pi.basisFun T (SchubertPivot.column (n := n) b)).ext
  intro i
  simp only [LinearMap.comp_apply,Pi.basisFun_apply,columnInclusion_single]
  simp [SchubertPrefix.frameMap,Matrix.mulVec_single]

/-- Whole column ranges are increasing without a rank or reducedness premise. -/
theorem frame_range_mono (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (h : b ≤ c) :
    LinearMap.range (SchubertPrefix.frameMap e T w L b) ≤
      LinearMap.range (SchubertPrefix.frameMap e T w L c) := by
  rintro z ⟨x,rfl⟩
  exact ⟨columnInclusion h x,congrArg (fun f => f x) (frame_factor e T w L h)⟩

/-- The normalized OLD graphs have whole incidence at their respective stage ranks. -/
theorem normalized_graph_mono (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    scalarGraph (pivotBasis e w b) T (normalized L b) ≤
      scalarGraph (pivotBasis e w c) T (normalized L c) := by
  rw [← scalar_frame_range e T w L hup hd b,← scalar_frame_range e T w L hup hd c]
  exact frame_range_mono e T w L h

/-- The mixed-rank incidence matrix vanishes as a whole matrix over the coefficient ring. -/
theorem normalized_incidence_zero (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    incidenceMatrix (pivotBasis e w b) (pivotBasis e w c) (normalized L b) (normalized L c) = 0 := by
  ext j i
  exact (incidence_iff _ _ _ _).mpr (normalized_graph_mono e T w L hup hd h) j i

/-- The map is induced by extension of the column labels. -/
def sheafStageMap (h : b ≤ c) :
    graphSheaf (I := SchubertPivot.column (n := n) b) T ⟶
      graphSheaf (I := SchubertPivot.column (n := n) c) T :=
  (tilde.functor (CommRingCat.of T)).map (ModuleCat.ofHom (columnInclusion h))

/-- The unnormalized inclusion triangle holds for every matrix. -/
theorem sheafStageMap_triangle (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (h : b ≤ c) :
    sheafStageMap T h ≫ sheafInclusion e T w L c = sheafInclusion e T w L b := by
  have he : ModuleCat.ofHom (columnInclusion (R := T) (n := n) h) ≫
      ModuleCat.ofHom (SchubertPrefix.frameMap e T w L c) =
      ModuleCat.ofHom (SchubertPrefix.frameMap e T w L b) := by
    apply ModuleCat.hom_ext
    exact frame_factor e T w L h
  exact ((tilde.functor (CommRingCat.of T)).map_comp _ _).symm.trans
    (congrArg (fun f => (tilde.functor (CommRingCat.of T)).map f) he)

/-- The maps compose, including repeated or empty stages. -/
theorem sheafStageMap_comp (h : b ≤ c) (g : c ≤ d) :
    sheafStageMap T (n := n) h ≫ sheafStageMap T g = sheafStageMap T (h.trans g) := by
  have he : ModuleCat.ofHom (columnInclusion (R := T) (n := n) h) ≫
      ModuleCat.ofHom (columnInclusion g) = ModuleCat.ofHom (columnInclusion (h.trans g)) := by
    apply ModuleCat.hom_ext
    exact columnInclusion_comp h g
  exact ((tilde.functor (CommRingCat.of T)).map_comp _ _).symm.trans
    (congrArg (fun f => (tilde.functor (CommRingCat.of T)).map f) he)

/-- Incidence has a unique whole factor through the same later raw inclusion. -/
theorem sheaf_incidence (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    ∃! f : graphSheaf (I := SchubertPivot.column (n := n) b) T ⟶
      graphSheaf (I := SchubertPivot.column (n := n) c) T,
      f ≫ sheafInclusion e T w L c = sheafInclusion e T w L b := by
  letI := sheaf_mono e T w L hup hd c
  have hf := sheafStageMap_triangle e T w L h
  exact ⟨sheafStageMap T h,hf,fun f hg =>
    (cancel_mono (sheafInclusion e T w L c)).mp (hg.trans hf.symm)⟩

/-- The two regular OLD chart points lift uniquely to the OLD whole closed incidence. -/
theorem affinePoint_incidence (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    ∃! z : NaiveOrthogonal.affineTest (A := k) T ⟶
      incidenceGluedOver (k := k) (V := V)
        (I := SchubertPivot.column (n := n) b) (J := SchubertPrefix.suffix n b)
        (I' := SchubertPivot.column (n := n) c) (J' := SchubertPrefix.suffix n c),
      z ≫ incidenceGluedInclusionOver =
        lift (affinePoint (k := k) T L b) (affinePoint (k := k) T L c) ≫
          incidenceChartMap (pivotBasis e w b,pivotBasis e w c) :=
  (affineUniversalPresentations_closed_incidence_iff (pivotBasis e w b) (pivotBasis e w c)
    _ _ (sheafInclusion e T w L b) (sheafInclusion e T w L c)
    _ _ (affinePoint_presented e T w L hup hd b) (affinePoint_presented e T w L hup hd c)).mpr
      (sheaf_incidence e T w L hup hd h)

/-- The derived families have whole incidence, rather than a supplied incidence premise. -/
theorem nativeFamily_incidence (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    QuotientFamilyIncidence (nativeFamily e T w L b) (nativeFamily e T w L c) := by
  apply (nativeQuotientFamilies_incidence_iff (pivotBasis e w b) (pivotBasis e w c) _ _).mp
  simpa only [nativeFamily_classifier,incidenceChartMap,lift_map] using
    affinePoint_incidence e T w L hup hd h

/-- Both unique source and quotient maps retain their whole carrier triangles. -/
theorem nativeFamily_incidence_maps (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c) :
    ∃! p : (quotientFamilySource (nativeFamily e T w L b) ⟶ quotientFamilySource (nativeFamily e T w L c)) ×
      (quotientFamilyQuotient (nativeFamily e T w L b) ⟶ quotientFamilyQuotient (nativeFamily e T w L c)),
      p.1 ≫ quotientFamilyInclusion (nativeFamily e T w L c) = quotientFamilyInclusion (nativeFamily e T w L b) ∧
        quotientFamilyProjection (nativeFamily e T w L b) ≫ p.2 = quotientFamilyProjection (nativeFamily e T w L c) :=
  (nativeQuotientFamilyIncidence_maps_iff (pivotBasis e w c) _ _).mp
    (nativeFamily_incidence e T w L hup hd h)

/-- Every scheme test receives incident families, without any flatness hypothesis. -/
theorem nativeFamily_incidence_test (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c)
    {X : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    QuotientFamilyIncidence
      (nativeQuotientFamilyPullback (pivotBasis e w b) f (nativeFamily e T w L b))
      (nativeQuotientFamilyPullback (pivotBasis e w c) f (nativeFamily e T w L c)) :=
  nativeQuotientFamilyIncidence_pullback (pivotBasis e w b) (pivotBasis e w c) f _ _
    (nativeFamily_incidence e T w L hup hd h)

/-- Each receiving classifier pair has a unique lift to the same whole closed incidence. -/
theorem nativeFamily_closed_incidence_test (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (h : b ≤ c)
    {X : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    ∃! z : X ⟶ incidenceGluedOver (k := k) (V := V)
      (I := SchubertPivot.column (n := n) b) (J := SchubertPrefix.suffix n b)
      (I' := SchubertPivot.column (n := n) c) (J' := SchubertPrefix.suffix n c),
      z ≫ incidenceGluedInclusionOver =
        lift (f ≫ affinePoint (k := k) T L b ≫ basisGluedChartOver (pivotBasis e w b))
          (f ≫ affinePoint (k := k) T L c ≫ basisGluedChartOver (pivotBasis e w c)) := by
  have hx := (nativeQuotientFamilies_incidence_iff (pivotBasis e w b) (pivotBasis e w c) _ _).mpr
    (nativeFamily_incidence_test e T w L hup hd h f)
  simpa only [nativeFamily_classifier_test] using hx

/-- The universal polynomial matrix supplies both structural equations internally. -/
theorem universalFamily_incidence (w : Equiv.Perm (Fin n)) (h : b ≤ c) :
    QuotientFamilyIncidence
      (nativeFamily e (MvPolynomial (SchubertPivot.lowerIndex n) k) w (SchubertPivot.universalLower k n) b)
      (nativeFamily e (MvPolynomial (SchubertPivot.lowerIndex n) k) w (SchubertPivot.universalLower k n) c) :=
  nativeFamily_incidence e _ w _ (SchubertPivot.universalLower_upper k n)
    (SchubertPivot.universalLower_diag k n) h

variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']
  {X : Over (NaiveOrthogonal.Base (A := k))}

omit [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] in
/-- Relabel quotient frames. The quotient object, projection and sections stay literal. -/
theorem quotientFrames_reindex (labels : J ≃ J') (Q : X.left.Modules)
    (π : nativeFamilyCarrier (V := V) X ⟶ Q) (hf : HasAffineQuotientFrames J X Q π) :
    HasAffineQuotientFrames J' X Q π := by
  intro x
  obtain ⟨R,a,ha,hxa,d,s,hs⟩ := hf x
  let t : quotientSheaf (J := J) R ≅ quotientSheaf (J := J') R :=
    (tilde.functor (CommRingCat.of R)).mapIso
      (LinearEquiv.piCongrLeft' R (fun _ : J => R) labels).toModuleIso
  exact ⟨R,a,ha,hxa,d ≪≫ t,s,hs⟩

/-- Reindexing stores the same source, quotient and both carrier maps. -/
def reindexFamily (labels : J ≃ J') (F : FramedQuotientFamily (V := V) J X) :
    FramedQuotientFamily (V := V) J' X :=
  ⟨quotientFamilySource F,quotientFamilyQuotient F,quotientFamilyInclusion F,quotientFamilyProjection F,
    quotientFamilyZero F,quotientFamilyIsCokernel F,
    ⟨quotientFamilyMono F,quotientFrames_reindex labels _ _ (quotientFamilyFrames F)⟩⟩

/-- Relabeling quotient frames preserves whole source incidence definitionally. -/
theorem reindexFamily_incidence {H H' : Type} [Fintype H] [Fintype H'] [DecidableEq H] [DecidableEq H']
    (labels : J ≃ J') (other : H ≃ H')
    (F : FramedQuotientFamily (V := V) J X) (G : FramedQuotientFamily (V := V) H X) :
    QuotientFamilyIncidence (reindexFamily labels F) (reindexFamily other G) ↔
      QuotientFamilyIncidence F G := Iff.rfl

/-- The complementary labels have EXACTLY the subspace complement rank. -/
def suffixRankEquiv (W : Submodule k V) :
    SchubertPrefix.suffix n (finrank k W) ≃ Fin (finrank k (complement W)) :=
  by
  letI := Module.Finite.of_basis e
  exact Fintype.equivOfCardEq (by
    have he := finrank_eq_card_basis e
    have hw := finrank_eq_card_basis (adaptedBasis W)
    have hl : finrank k W ≤ n := by simpa only [he,Fintype.card_fin] using Submodule.finrank_le W
    have hp : Fintype.card (SchubertPivot.column (n := n) (finrank k W)) = finrank k W :=
      SchubertPivot.prefix_card (n := n) ⟨finrank k W,by omega⟩
    have hs := Fintype.card_congr (SchubertPrefix.splitEquiv (n := n) (finrank k W))
    simp only [Fintype.card_sum,Fintype.card_fin] at he hw hs ⊢
    omega)

/-- The normalized family at the rank. Only its quotient labels are relabeled. -/
def ownRankFamily (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (W : Submodule k V) :
    FramedQuotientFamily (V := V) (Fin (finrank k (complement W)))
      (NaiveOrthogonal.affineTest (A := k) T) :=
  reindexFamily (suffixRankEquiv e W) (nativeFamily e T w L (finrank k W))

/-- Own-rank families retain both whole carrier maps. -/
theorem ownRankFamily_maps (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (W : Submodule k V) :
    quotientFamilyInclusion (ownRankFamily e T w L W) =
        quotientFamilyInclusion (nativeFamily e T w L (finrank k W)) ∧
      quotientFamilyProjection (ownRankFamily e T w L W) =
        quotientFamilyProjection (nativeFamily e T w L (finrank k W)) := ⟨rfl,rfl⟩

/-- Subspace inclusion supplies the precise own-rank inequality and whole moving incidence. -/
theorem ownRankFamily_incidence (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (W U : Submodule k V) (h : W ≤ U) :
    QuotientFamilyIncidence (ownRankFamily e T w L W) (ownRankFamily e T w L U) := by
  letI := Module.Finite.of_basis e
  exact nativeFamily_incidence e T w L hup hd (Submodule.finrank_mono h)

end LocalDensityMass.SchubertStageIncidence

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertStageIncidence SubspaceGraphChart
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (T : Type u) [CommRing T] [Algebra K T]
  (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) T)
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- Every Scheme receives a unique whole point of same Z, at every rank.
The ordered profile and structural equations supply all incidences internally. -/
theorem quotientFieldSchubertMovingFlag_exists
    (hs : s.Pairwise (· ≤ ·)) (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    {X : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ NaiveOrthogonal.affineTest (A := K) T) :
    ∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      ∀ t, z ≫ L.quotientFieldFiniteFlagProjection D m hm K s t =
        nativeQuotientFamilyClassifier (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
          (nativeQuotientFamilyPullback (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t)) f
            (ownRankFamily e T w M (s.get t))) := by
  apply (L.quotientFieldFiniteFamilyIncidence_components_iff D m hm K s
    (fun t => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t)) _).mpr
  intro ij
  exact nativeQuotientFamilyIncidence_pullback _ _ f _ _
    (ownRankFamily_incidence e T w M hup hd _ _ (hs.rel_get_of_le ij.property))

/-- Regular moving flag in same Z, with no incidence certificate as a premise. -/
def quotientFieldSchubertMovingFlag
    (hs : s.Pairwise (· ≤ ·)) (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1) :
    NaiveOrthogonal.affineTest (A := K) T ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  (L.quotientFieldSchubertMovingFlag_exists D m hm K e T w M s hs hup hd (𝟙 _)).choose

/-- The regular flag retains every exact stage classifier and rank. -/
theorem quotientFieldSchubertMovingFlag_projection
    (hs : s.Pairwise (· ≤ ·)) (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    (t : Fin s.length) :
    L.quotientFieldSchubertMovingFlag D m hm K e T w M s hs hup hd ≫
        L.quotientFieldFiniteFlagProjection D m hm K s t =
      nativeQuotientFamilyClassifier (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
        (ownRankFamily e T w M (s.get t)) := by
  simpa only [quotientFieldSchubertMovingFlag,nativeQuotientFamilyClassifier_pullback,Category.id_comp] using
    (L.quotientFieldSchubertMovingFlag_exists D m hm K e T w M s hs hup hd (𝟙 _)).choose_spec.1 t

/-- Every Scheme test of the regular moving flag is its exact pulled own-rank family classifier. -/
theorem quotientFieldSchubertMovingFlag_test
    (hs : s.Pairwise (· ≤ ·)) (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    {X : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ NaiveOrthogonal.affineTest (A := K) T)
    (t : Fin s.length) :
    (f ≫ L.quotientFieldSchubertMovingFlag D m hm K e T w M s hs hup hd) ≫
        L.quotientFieldFiniteFlagProjection D m hm K s t =
      nativeQuotientFamilyClassifier (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
        (nativeQuotientFamilyPullback (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t)) f
          (ownRankFamily e T w M (s.get t))) := by
  rw [Category.assoc,L.quotientFieldSchubertMovingFlag_projection,nativeQuotientFamilyClassifier_pullback]

/-- The same Borel supplies its reference basis, ordered profile and all universal moving incidences.
No reference basis, completeness, normalization or incidence premise is supplied. -/
theorem quotientFieldBorelSchubertUniversalMovingFlags :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
        ∀ w : Equiv.Perm (Fin N), ∀ (X : Over (NaiveOrthogonal.Base (A := K)))
          (f : X ⟶ NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K)),
          ∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K),
            ∀ t, z ≫ L.quotientFieldFiniteFlagProjection D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) t =
              nativeQuotientFamilyClassifier (L.quotientFieldSubspaceGraphBasis D m hm K
                ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))
                (nativeQuotientFamilyPullback (L.quotientFieldSubspaceGraphBasis D m hm K
                  ((L.quotientFieldBorelChevalleyFlag D m hm K).get t)) f
                  (ownRankFamily e (MvPolynomial (SchubertPivot.lowerIndex N) K) w
                    (SchubertPivot.universalLower K N) ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  refine ⟨N,e,he,?_⟩
  intro w X f
  exact L.quotientFieldSchubertMovingFlag_exists D m hm K e _ w _ _
    (L.quotientFieldCompleteFlag_ordered D m hm K _
      (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K)))
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) f

/-- The OLD whole pivot quotient now has a regular map into same Z. -/
def quotientFieldSchubertQuotientFlag (hs : s.Pairwise (· ≤ ·)) :
    SchubertPivot.quotientObject K w ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  SchubertPivot.quotientInclusion K w ≫
    L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K)
      w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)

/-- The inversion coordinates give a regular flag map, without a pivot-open claim. -/
def quotientFieldSchubertInversionFlag (hs : s.Pairwise (· ≤ ·)) :
    AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K) ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  AffineEtaleReduction.affineMap (SchubertPivot.retain K w) ≫
    L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K)
      w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)

/-- The old quotient Iso retains the exact map into same Z. -/
theorem quotientFieldSchubertQuotientFlag_triangle (hs : s.Pairwise (· ≤ ·)) :
    (SchubertPivot.quotientIso K w).inv ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs =
      L.quotientFieldSchubertInversionFlag D m hm K e w s hs := by
  let g : AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
    L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K)
      w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
  change (SchubertPivot.quotientIso K w).inv ≫ (SchubertPivot.quotientInclusion K w ≫ g) =
    AffineEtaleReduction.affineMap (SchubertPivot.retain K w) ≫ g
  exact (Category.assoc _ _ g).symm.trans
    (congrArg (fun f => f ≫ g) (SchubertPivot.quotientIso_triangle K w))

end LocalDensityMass.BasedLattice
