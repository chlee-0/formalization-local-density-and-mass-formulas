import LocalDensityMass.Invariants.QuotientBorelFlagSchubertGaussianInduction
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagValuative
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertUnitMinors

/-! Factor field flags through their Schubert cell maps.
The field statement is separate from detection of all underlying Scheme points. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Equality in the same rational carrier gives equality of the chart maps. -/
theorem rationalChart_eq_of_graph (b c : Basis (I ⊕ J) k V)
    (p q : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J)
    (h : rationalGraphSubspace b ((coordinates p).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) =
      rationalGraphSubspace c ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k))) :
    p ≫ basisGluedChartOver b = q ≫ basisGluedChartOver c := by
  apply basisGluedChart_eq_of_normalized_graph b c p q
  exact Submodule.map_injective_of_injective (TensorProduct.lid k V).injective h

/-- The exact family classifier is detected by the extracted field graph in a chosen chart. -/
theorem rationalFamily_classifier_iff_graph (b c : Basis (I ⊕ J) k V)
    (F : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k))
    (p : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J) :
    p ≫ basisGluedChartOver c = nativeQuotientFamilyClassifier b F ↔
      rationalFamilySubspace b F = rationalGraphSubspace c
        ((coordinates p).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) := by
  constructor
  · exact rationalFamilySubspace_of_chart b c F p
  · intro h
    let d := rationalChart (nativeQuotientFamilyClassifier b F)
    have he := rationalChart_eq_of_graph d.1 c d.2.val p h
    exact he.symm.trans d.2.property
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SchubertFieldCover
open SchubertChartIndex SchubertNormalization SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {N : ℕ} (e : Basis (Fin N) k V) (w : Equiv.Perm (Fin N)) (W : Submodule k V)

/-- The own-rank field chart retains the relabeled normalized coefficients. -/
theorem ownRankPoint_coordinates (M : Matrix (Fin N) (Fin N) k) :
    (coordinates (ownRankPoint k e W M)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k) =
      (normalized M (finrank k W)).submatrix (SchubertStageIncidence.suffixRankEquiv e W).symm
        (columnRankEquiv e W).symm := by
  rw [ownRankPoint,relabelPoint_coordinates,affinePoint,point_coordinates]
  ext i j
  exact (NaiveOrthogonal.affineGlobalEquiv (A := k) k).apply_symm_apply _

/-- Finite own-rank labels keep the entire rational graph. -/
theorem ownRankPoint_graph (M : Matrix (Fin N) (Fin N) k) :
    rationalGraphSubspace (ownRankBasis e w W)
      ((coordinates (ownRankPoint k e W M)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) =
        rationalGraphSubspace (pivotBasis e w (finrank k W)) (normalized M (finrank k W)) := by
  rw [ownRankPoint_coordinates]
  exact congrArg (fun Q : Submodule k (k ⊗[k] V) => Q.map (TensorProduct.lid k V).toLinearMap)
    (scalarGraph_relabel (pivotBasis e w (finrank k W)) (columnRankEquiv e W)
      (SchubertStageIncidence.suffixRankEquiv e W) k (normalized M (finrank k W)))

variable (S T : Type u) [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The Spec coefficient map is the algebra map followed by the OLD affine-global Iso. -/
theorem spec_coordinates (φ : S →ₐ[k] T) :
    NaiveOrthogonal.affineOverHomEquiv S (NaiveOrthogonal.affineTest (A := k) T)
      (AffineEtaleReduction.affineMap φ) =
      (NaiveOrthogonal.affineGlobalEquiv (A := k) T).symm.toAlgHom.comp φ := by
  let f : NaiveOrthogonal.affineTest (A := k) T ⟶ NaiveOrthogonal.affineTest (A := k) S :=
    AffineEtaleReduction.affineMap φ
  have h : NaiveOrthogonal.affineOverHomEquiv S _ (𝟙 _ ≫ f) =
      (NaiveOrthogonal.affineOverHomEquiv T _ (𝟙 _)).comp φ :=
    ComponentAffine.coordinates_spec_comp S T (NaiveOrthogonal.affineTest (A := k) T) (𝟙 _) φ
  have he := congrArg (NaiveOrthogonal.affineOverHomEquiv S _) (Category.id_comp f)
  exact he.symm.trans (h.trans (congrArg (fun ψ => ψ.comp φ) (affine_identity_coordinates T)))

/-- Own-rank chart points commute with the coefficient map, including their finite labels. -/
theorem ownRankPoint_map (φ : S →ₐ[k] T) (M : Matrix (Fin N) (Fin N) S)
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1) :
    AffineEtaleReduction.affineMap φ ≫ ownRankPoint S e W M = ownRankPoint T e W (M.map φ.toRingHom) := by
  let f : NaiveOrthogonal.affineTest (A := k) T ⟶ NaiveOrthogonal.affineTest (A := k) S :=
    AffineEtaleReduction.affineMap φ
  have hp : f ≫ affinePoint (k := k) S M (finrank k W) =
      affinePoint (k := k) T (M.map φ.toRingHom) (finrank k W) := by
    apply SubspaceGraphChart.hom_ext
    rw [affinePoint_coordinates_test]
    have hf : NaiveOrthogonal.affineOverHomEquiv S _ f =
        (NaiveOrthogonal.affineGlobalEquiv (A := k) T).symm.toAlgHom.comp φ := spec_coordinates S T φ
    rw [hf,affinePoint,point_coordinates,
      ← SchubertReconstruction.normalized_map S φ.toRingHom M hup hd (finrank k W)]
    rfl
  exact (relabelPoint_test (columnRankEquiv e W) (SchubertStageIncidence.suffixRankEquiv e W) f _).symm.trans
    (congrArg (relabelPoint (columnRankEquiv e W) (SchubertStageIncidence.suffixRankEquiv e W)) hp)
end LocalDensityMass.SchubertFieldCover

namespace LocalDensityMass.SchubertPivot
variable {R : Type u} [CommRing R] {n : ℕ}

/-- Evaluate the strict lower variables at the same matrix entries. -/
def evaluate (M : Matrix (Fin n) (Fin n) R) : MvPolynomial (lowerIndex n) R →ₐ[R] R :=
  MvPolynomial.aeval (fun ij => M ij.val.1 ij.val.2)

/-- Upper-zero and unit diagonal equations recover the entire matrix. -/
theorem evaluate_universal (M : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1) :
    (universalLower R n).map (evaluate M).toRingHom = M := by
  ext i j
  by_cases h : j < i
  · simp [universalLower,h,evaluate]
  · by_cases he : i=j
    · subst j
      simp [universalLower,hd]
    · have hi : i < j := lt_of_le_of_ne (le_of_not_gt h) he
      simp [universalLower,h,he,evaluate,hup i j hi]

/-- The whole universal pivot ideal is annihilated without radicalization. -/
theorem evaluate_ideal (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R)
    (hfor : ∀ i j, w j < w i → M i j = 0) :
    ideal (universalLower R n) w ≤ RingHom.ker (evaluate M).toRingHom := by
  rw [universal_ideal_eq,forbiddenCoordinates,Ideal.span_le]
  rintro x ⟨ij,rfl⟩
  change evaluate M (MvPolynomial.X _) = 0
  simp [evaluate,hfor ij.val.1 ij.val.2 ij.property.2]

/-- The matrix defines a point of the OLD whole pivot quotient. -/
def quotientPoint (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R)
    (hfor : ∀ i j, w j < w i → M i j = 0) :
    NaiveOrthogonal.affineTest (A := R) R ⟶ quotientObject R w :=
  AffineEtaleReduction.affineMap (Ideal.Quotient.liftₐ _ (evaluate M) (fun _ hx => evaluate_ideal w M hfor hx))

/-- Its closed inclusion retains the coefficient evaluation. -/
theorem quotientPoint_triangle (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R)
    (hfor : ∀ i j, w j < w i → M i j = 0) :
    quotientPoint w M hfor ≫ quotientInclusion R w = AffineEtaleReduction.affineMap (evaluate M) := by
  let ψ := Ideal.Quotient.liftₐ (ideal (universalLower R n) w) (evaluate M)
    (fun x hx => show evaluate M x = 0 from evaluate_ideal w M hfor hx)
  change AffineEtaleReduction.affineMap ψ ≫
    AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ R (ideal (universalLower R n) w)) = _
  exact (AffineEtaleReduction.affineMap_comp _ ψ).symm.trans (congrArg
    (fun f => AffineEtaleReduction.affineMap f) (show ψ.comp (Ideal.Quotient.mkₐ R _) = evaluate M from rfl))
end LocalDensityMass.SchubertPivot

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertGaussianInduction SchubertNormalization SubspaceGraphChart SchubertFieldCover SchubertChartIndex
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
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "bs" => (fun t : Fin s.length => L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
local notation "P" => L.quotientFieldFlagRationalSubspace D m hm K s bs

local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K

/-- Equality of the extracted graphs gives EACH stage-classifier equation. -/
theorem quotientFieldFlagGaussian_stage_classifier
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) K)
    (hg : ∀ t : Fin s.length, P q t = rationalGraphSubspace
      (pivotBasis e w (finrank K (s.get t))) (normalized M (finrank K (s.get t))))
    (t : Fin s.length) :
    (toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫
      L.quotientFieldFiniteFlagProjection D m hm K s t =
        ownRankPoint K e (s.get t) M ≫ basisGluedChartOver (ownRankBasis e w (s.get t)) := by
  let Fq := L.quotientFieldFlagRationalFamily D m hm K s bs q
  have hp := (rationalFamily_classifier_iff_graph (bs t) (ownRankBasis e w (s.get t))
    (Fq.val t) (ownRankPoint K e (s.get t) M)).mpr
      ((hg t).trans (ownRankPoint_graph e w (s.get t) M).symm)
  have hf := congrArg (fun v => v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t)
    (L.quotientFieldFlagRationalFamily_classifier D m hm K s bs q)
  rw [L.quotientFieldFlagClassifier_stage] at hf
  exact hf.symm.trans hp.symm

/-- All stage equations identify the entire moving flag map. -/
theorem quotientFieldFlagGaussian_movingFlag
    (hs : s.Pairwise (· ≤ ·))
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) K)
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    (hg : ∀ t : Fin s.length, P q t = rationalGraphSubspace
      (pivotBasis e w (finrank K (s.get t))) (normalized M (finrank K (s.get t)))) :
    L.quotientFieldSchubertMovingFlag D m hm K e K w M s hs hup hd =
      toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  apply L.quotientFieldFlag_hom_ext D m hm K s
  intro t
  rw [L.quotientFieldSchubertMovingFlag_projection,ownRankFamily_classifier]
  exact (L.quotientFieldFlagGaussian_stage_classifier D m hm K e s q w M hg t).symm

/-- Evaluation of the same universal lower coordinates gives the moving flag. -/
theorem quotientFieldSchubertUniversalFlag_evaluate
    (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) K) (hs : s.Pairwise (· ≤ ·))
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1) :
    AffineEtaleReduction.affineMap (SchubertPivot.evaluate M) ≫
      L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K)
        w (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) =
      L.quotientFieldSchubertMovingFlag D m hm K e K w M s hs hup hd := by
  let f : kTest ⟶ NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) :=
    AffineEtaleReduction.affineMap (SchubertPivot.evaluate M)
  change f ≫ _ = _
  apply L.quotientFieldFlag_hom_ext D m hm K s
  intro t
  rw [Category.assoc,L.quotientFieldSchubertMovingFlag_projection,
    L.quotientFieldSchubertMovingFlag_projection,ownRankFamily_classifier,ownRankFamily_classifier]
  have hp : f ≫ ownRankPoint _ e (s.get t) (SchubertPivot.universalLower K N) =
      ownRankPoint K e (s.get t) ((SchubertPivot.universalLower K N).map (SchubertPivot.evaluate M).toRingHom) :=
    ownRankPoint_map e (s.get t) _ K (SchubertPivot.evaluate M)
      (SchubertPivot.universalLower K N) (SchubertPivot.universalLower_upper K N)
      (SchubertPivot.universalLower_diag K N)
  rw [SchubertPivot.evaluate_universal M hup hd] at hp
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => z ≫ basisGluedChartOver (ownRankBasis e w (s.get t))) hp)

/-- The Gaussian matrix defines a whole OLD quotient point with the flag triangle. -/
theorem quotientFieldFlagGaussian_quotientFlag
    (hs : s.Pairwise (· ≤ ·))
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) K)
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    (hfor : ∀ i j, w j < w i → M i j = 0)
    (hg : ∀ t : Fin s.length, P q t = rationalGraphSubspace
      (pivotBasis e w (finrank K (s.get t))) (normalized M (finrank K (s.get t)))) :
    SchubertPivot.quotientPoint w M hfor ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs =
      toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  let i : SchubertPivot.quotientObject K w ⟶
      NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) :=
    SchubertPivot.quotientInclusion K w
  let f : kTest ⟶ NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) :=
    AffineEtaleReduction.affineMap (SchubertPivot.evaluate M)
  change SchubertPivot.quotientPoint w M hfor ≫ (i ≫ _) = _
  have ht : SchubertPivot.quotientPoint w M hfor ≫ i = f := SchubertPivot.quotientPoint_triangle w M hfor
  rw [← Category.assoc,ht]
  exact (L.quotientFieldSchubertUniversalFlag_evaluate D m hm K e s w M hs hup hd).trans
    (L.quotientFieldFlagGaussian_movingFlag D m hm K e s hs q w M hup hd hg)

/-- The OLD quotient/inversion Iso retains the Gaussian field point and Z triangle. -/
theorem quotientFieldFlagGaussian_inversionFlag
    (hs : s.Pairwise (· ≤ ·))
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (w : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) K)
    (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
    (hfor : ∀ i j, w j < w i → M i j = 0)
    (hg : ∀ t : Fin s.length, P q t = rationalGraphSubspace
      (pivotBasis e w (finrank K (s.get t))) (normalized M (finrank K (s.get t)))) :
    (SchubertPivot.quotientPoint w M hfor ≫ (SchubertPivot.quotientIso K w).hom) ≫
        L.quotientFieldSchubertInversionFlag D m hm K e w s hs =
      toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  rw [← L.quotientFieldSchubertQuotientFlag_triangle D m hm K e w s hs]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  exact L.quotientFieldFlagGaussian_quotientFlag D m hm K e s hs q w M hup hd hfor hg

/-- Every canonical field flag map has a unique OLD quotient lift for some label.
The compatible induction is consumed internally. No Gaussian or stage-graph certificate is supplied. -/
theorem quotientFieldSchubertQuotientFlag_field_cover
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : kTest ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃ w : Equiv.Perm (Fin N), ∃! z : kTest ⟶ SchubertPivot.quotientObject K w,
      z ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs = x := by
  let i : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  let q := (L.quotientFieldFlagClassEquiv D m hm K s bs).symm (i.inv ≫ x)
  have hx : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q = x := by
    have he : toUnit kTest = i.hom := Subsingleton.elim _ _
    rw [he,show L.quotientFieldFlagClassEquiv D m hm K s bs q = i.inv ≫ x from
      (L.quotientFieldFlagClassEquiv D m hm K s bs).apply_symm_apply _,Iso.hom_inv_id_assoc]
  obtain ⟨w,f,hup,hd,hfor,hg⟩ := L.quotientFieldFlagGaussian_complete D m hm K e s hc q
  have hz := (L.quotientFieldFlagGaussian_quotientFlag D m hm K e s hs q w
    (columnMatrix e w f) hup hd hfor (fun t => (hg t).2)).trans hx
  have := L.quotientFieldSchubertQuotientFlag_mono D m hm K e w s hs hc
  exact ⟨w,_,hz,fun z h => (cancel_mono
    (L.quotientFieldSchubertQuotientFlag D m hm K e w s hs)).mp (h.trans hz.symm)⟩

/-- The same field flag map factors through the OLD inversion-coordinate affine Scheme. -/
theorem quotientFieldSchubertInversionFlag_field_cover
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : kTest ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃ w : Equiv.Perm (Fin N), ∃! z : kTest ⟶
      AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K),
      z ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs = x := by
  obtain ⟨w,z,hz,_⟩ := L.quotientFieldSchubertQuotientFlag_field_cover D m hm K e s hs hc x
  have := L.quotientFieldSchubertInversionFlag_mono D m hm K e w s hs hc
  have ht : (z ≫ (SchubertPivot.quotientIso K w).hom) ≫
      L.quotientFieldSchubertInversionFlag D m hm K e w s hs = x := by
    rw [← L.quotientFieldSchubertQuotientFlag_triangle D m hm K e w s hs]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    exact hz
  exact ⟨w,_,ht,fun y h => (cancel_mono
    (L.quotientFieldSchubertInversionFlag D m hm K e w s hs)).mp (h.trans ht.symm)⟩

/-- Canonical field points have EXACTLY ONE cell label and EXACTLY ONE cell lift.
This is a field-map cover, not an all-underlying-points or arbitrary-Scheme single-label assertion. -/
theorem quotientFieldSchubertCell_field_cover
    (hs : s.Pairwise (· ≤ ·))
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (x : kTest ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃! w : Equiv.Perm (Fin N), ∃! z : kTest ⟶ L.quotientFieldSchubertCellObject D m hm K e w s,
      z ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s = x := by
  obtain ⟨w,z,hz,_⟩ := L.quotientFieldSchubertInversionFlag_field_cover D m hm K e s hs hc x
  let y := z ≫ (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv
  have hy : y ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s = x :=
    (Category.assoc _ _ _).trans ((congrArg (fun f => z ≫ f)
      (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).1).trans hz)
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  have : Mono (L.quotientFieldSchubertCellInclusion D m hm K e w s) := Over.mono_of_mono_left _
  refine ⟨w,⟨y,hy,fun v h => (cancel_mono
    (L.quotientFieldSchubertCellInclusion D m hm K e w s)).mp (h.trans hy.symm)⟩,?_⟩
  rintro v ⟨g,hg,_⟩
  exact (L.quotientFieldSchubertCell_field_label_unique D m hm K e w s hs hc v y g
    (hy.trans hg.symm)).symm

/-- Same chosen Borel supplies basis, reference memberships, order and COMPLETE coverage internally.
Every canonical field flag map has a unique cell label and lift, including N=0. -/
theorem quotientFieldBorelSchubertCell_field_cover :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ x : kTest ⟶ L.quotientFieldFiniteFlagSpace D m hm K
        (L.quotientFieldBorelChevalleyFlag D m hm K),
        ∃! w : Equiv.Perm (Fin N), ∃! z : kTest ⟶ L.quotientFieldSchubertCellObject D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K),
          z ≫ L.quotientFieldSchubertCellInclusion D m hm K e w
            (L.quotientFieldBorelChevalleyFlag D m hm K) = x := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,fun x => L.quotientFieldSchubertCell_field_cover D m hm K e _ hs hc x⟩
end LocalDensityMass.BasedLattice
