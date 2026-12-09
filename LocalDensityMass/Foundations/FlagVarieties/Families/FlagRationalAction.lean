import LocalDensityMass.Foundations.FlagVarieties.Families.FlagRationalSubspaces
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagStabilizerConnected

/-! The regular action on the same extracted rational subspaces.
All coefficient normalization uses the affine global-section Iso. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Exact section-ring normalization followed by the tensor-unit Iso. -/
def rationalCarrierIso :
    (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k)) ⊗[k] V ≃ₗ[k] V :=
  ((NaiveOrthogonal.affineGlobalEquiv (A := k) k).toLinearEquiv.rTensor V).trans
    (TensorProduct.lid k V)

/-- The whole graph, with scalars restricted, normalizes to the same vector subspace. -/
theorem rationalCarrierIso_graph (b : Basis (I ⊕ J) k V)
    (A : Matrix J I (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))) :
    ((scalarGraph b _ A).restrictScalars k).map (rationalCarrierIso (k := k) (V := V)).toLinearMap =
      rationalGraphSubspace b (A.map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) := by
  let a := NaiveOrthogonal.affineGlobalEquiv (A := k) k
  have he (z : NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k) ⊗[k] V) :
      rationalCarrierIso z = (TensorProduct.lid k V) (ScalarExtension.map a.toAlgHom z) := rfl
  apply le_antisymm
  · rintro z ⟨y,hy,rfl⟩
    change rationalCarrierIso y ∈ _
    rw [he]
    obtain ⟨x,rfl⟩ := (show y ∈ LinearMap.range (scalarEmbedding b _ A) by
      rwa [scalarEmbedding_range])
    rw [scalarEmbedding_change]
    exact ⟨_,by rw [← scalarEmbedding_range]; exact ⟨_,rfl⟩,rfl⟩
  · rintro z ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := (show y ∈ LinearMap.range (scalarEmbedding b k (A.map a)) by
      rwa [scalarEmbedding_range])
    refine ⟨scalarEmbedding b _ A (a.symm ∘ x),?_,?_⟩
    · change scalarEmbedding b _ A _ ∈ scalarGraph b _ A
      rw [← scalarEmbedding_range]; exact ⟨_,rfl⟩
    · change rationalCarrierIso _ = (TensorProduct.lid k V) _
      rw [he,scalarEmbedding_change]
      congr 2
      funext i
      exact a.apply_symm_apply (x i)

/-- The same section-ring operator, conjugated by the carrier Iso. -/
def rationalOperator
    (f : Module.End (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))
      (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k) ⊗[k] V)) : Module.End k V :=
  (rationalCarrierIso (k := k) (V := V)).toLinearMap.comp
    ((f.restrictScalars k).comp (rationalCarrierIso (k := k) (V := V)).symm.toLinearMap)

/-- Whole section-ring images give exact images in the base-field carrier. -/
theorem rationalOperator_graph (b c : Basis (I ⊕ J) k V)
    (A B : Matrix J I (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k)))
    (f : Module.End (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))
      (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k) ⊗[k] V))
    (h : (scalarGraph b _ A).map f = scalarGraph c _ B) :
    (rationalGraphSubspace b (A.map (NaiveOrthogonal.affineGlobalEquiv (A := k) k))).map
      (rationalOperator f) =
      rationalGraphSubspace c (B.map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) := by
  rw [← rationalCarrierIso_graph,← rationalCarrierIso_graph]
  let e := rationalCarrierIso (k := k) (V := V)
  apply le_antisymm
  · rintro z ⟨y,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨f x,?_,?_⟩
    · change f x ∈ scalarGraph c _ B
      rw [← h]; exact ⟨x,hx,rfl⟩
    · change e (f x) = e (f (e.symm (e x)))
      rw [e.symm_apply_apply]
  · rintro z ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (show y ∈ (scalarGraph b _ A).map f by rwa [h])
    refine ⟨e x,⟨x,hx,rfl⟩,?_⟩
    change e (f (e.symm (e x))) = e (f x)
    rw [e.symm_apply_apply]

/-- Normalization retains every coefficient in the same vector basis. -/
theorem rationalCarrierIso_repr (b : Basis (I ⊕ J) k V)
    (z : NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k) ⊗[k] V)
    (i : I ⊕ J) :
    b.repr (rationalCarrierIso z) i =
      (NaiveOrthogonal.affineGlobalEquiv (A := k) k) ((b.baseChange _).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Finsupp.zero_apply]
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul r v =>
    change b.repr ((NaiveOrthogonal.affineGlobalEquiv (A := k) k) r • v) i = _
    rw [Basis.baseChange_repr_tmul]
    simp [Algebra.smul_def,mul_comm]

/-- The normalized operator has exactly its matrix evaluated in k. -/
theorem rationalOperator_toMatrix (b : Basis (I ⊕ J) k V)
    (f : Module.End (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))
      (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k) ⊗[k] V)) :
    LinearMap.toMatrix b b (rationalOperator f) =
      (LinearMap.toMatrix (b.baseChange _) (b.baseChange _) f).map
        (NaiveOrthogonal.affineGlobalEquiv (A := k) k) := by
  have hb (j : I ⊕ J) : (rationalCarrierIso (k := k) (V := V)).symm (b j) =
      (b.baseChange (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))) j := by
    apply (rationalCarrierIso (k := k) (V := V)).injective
    rw [LinearEquiv.apply_symm_apply]
    simp [rationalCarrierIso,Basis.baseChange_apply]
  ext i j
  simp only [LinearMap.toMatrix_apply,Matrix.map_apply]
  change b.repr (rationalCarrierIso (f ((rationalCarrierIso (k := k) (V := V)).symm (b j)))) i = _
  rw [hb,rationalCarrierIso_repr]

/-- ANY chart of the whole classifier gives the same extracted vector subspace. -/
theorem rationalFamilySubspace_of_chart (b c : Basis (I ⊕ J) k V)
    (F : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k))
    (p : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J)
    (hp : p ≫ basisGluedChartOver c = nativeQuotientFamilyClassifier b F) :
    rationalFamilySubspace b F = rationalGraphSubspace c
      ((coordinates p).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) := by
  let d := rationalChart (nativeQuotientFamilyClassifier b F)
  have h := (basisGluedChart_eq_iff (NaiveOrthogonal.affineTest (A := k) k)
    d.1 c d.2.val p).mp (d.2.property.trans hp.symm)
  have h' := le_antisymm
    ((scalarGraph_incidence_change_iff d.1 c
      (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective _ _).mpr h.le)
    ((scalarGraph_incidence_change_iff c d.1
      (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective _ _).mpr h.ge)
  exact congrArg (fun W => W.map (TensorProduct.lid k V).toLinearMap) h'

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.GraphChartMorphismDescent
/-- A field-valued map factors whole through one open of a covering family. -/
theorem rational_open_factor {k : Type u} [Field k] {P : Over (NaiveOrthogonal.Base (A := k))}
    {Qidx : Type*} (U : Qidx → Over (NaiveOrthogonal.Base (A := k))) (j : ∀ i, U i ⟶ P)
    [∀ i, IsOpenImmersion (j i).left]
    (hc : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)
    (v : NaiveOrthogonal.affineTest (A := k) k ⟶ P) :
    ∃ i, ∃ p : NaiveOrthogonal.affineTest (A := k) k ⟶ U i, p ≫ j i = v := by
  obtain ⟨i,y,hy⟩ := hc (v.left (IsLocalRing.closedPoint k))
  letI : Subsingleton (NaiveOrthogonal.affineTest (A := k) k).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have hr : Set.range v.left ⊆ Set.range (j i).left := by
    rintro z ⟨x,rfl⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst x
    exact ⟨y,hy⟩
  let p := IsOpenImmersion.lift (j i).left v.left hr
  have hp : p ≫ (j i).left = v.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨i,Over.homMk p ?_,Over.OverMorphism.ext hp⟩
  rw [← (j i).w,← Category.assoc,hp]
  exact v.w
end LocalDensityMass.GraphChartMorphismDescent

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]
open SubspaceGraphChart
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K

/-- Both regular operators have a rational output chart and whole graph image. -/
theorem quotientFieldGraphRationalTransform_image
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (g : kTest ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (p : kTest ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    ∃ (e : L.quotientFieldGraphInputBasis D m hm K W)
      (r : kTest ⟶ L.quotientFieldSubspaceGraphChart D m hm K W),
      r ≫ basisGluedChartOver e =
        lift g (p ≫ basisGluedChartOver c) ≫
          L.quotientFieldGraphGlobalTransform D m hm K W d ∧
      (scalarGraph c (NaiveOrthogonal.globalRing kTest) (coordinates p)).map
        (L.quotientFieldFlagOperator D m hm K kTest g d) =
          scalarGraph e (NaiveOrthogonal.globalRing kTest) (coordinates r) := by
  let U := L.quotientFieldGraphInputPivotObject D m hm K W c d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W c d
  letI := L.quotientFieldGraphInputPivotInclusion_open D m hm K W c d
  obtain ⟨σ,z,hz⟩ := GraphChartMorphismDescent.rational_open_factor U j
    (L.quotientFieldGraphInputPivot_cover D m hm K W c d) (lift g p)
  refine ⟨permutationBasis (L.quotientFieldSubspaceGraphBasis D m hm K W) σ,
    z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ,?_,?_⟩
  · have hv := L.quotientFieldGraphInputTransform_tests D m hm K W c d kTest σ z
    rw [hz] at hv
    exact hv.symm.trans
      (L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W c d kTest g p).symm
  · have hi := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ kTest z
    rw [← Category.assoc _ _ (snd _ _),← Category.assoc _ _ (fst _ _),hz,
      lift_snd,lift_fst] at hi
    exact hi

/-- The whole regular action equation transports the extracted vector subspace exactly. -/
theorem quotientFieldGraphRationalFamily_transform
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (b : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (g : kTest ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (F0 G0 : FramedQuotientFamily
      (V := L.quotientFieldBorelLineIndex D m hm K → K)
      (Fin (finrank K (complement W))) kTest)
    (h : nativeQuotientFamilyClassifier b G0 =
      lift g (nativeQuotientFamilyClassifier b F0) ≫
        L.quotientFieldGraphGlobalTransform D m hm K W d) :
    (rationalFamilySubspace b F0).map
      (rationalOperator (L.quotientFieldFlagOperator D m hm K kTest g d)) =
        rationalFamilySubspace b G0 := by
  let c := rationalChart (nativeQuotientFamilyClassifier b F0)
  obtain ⟨e,r,hr,hi⟩ := L.quotientFieldGraphRationalTransform_image D m hm K W c.1 d g c.2.val
  have hout : r ≫ basisGluedChartOver e = nativeQuotientFamilyClassifier b G0 := by
    rw [hr,c.2.property]
    exact h.symm
  rw [rationalFamilySubspace_of_chart b e G0 r hout]
  exact rationalOperator_graph c.1 e _ _ _ hi

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- Every represented flag intertwines both old rational operators at EACH rank. -/
theorem quotientFieldFlagRationalSubspace_transform (d : Bool)
    (g : SpecPoint ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) :
    (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
      (rationalOperator (L.quotientFieldFlagOperator D m hm K kTest (toUnit kTest ≫ g) d)) =
    L.quotientFieldFlagRationalSubspace D m hm K s bs
      (L.quotientFieldFlagClassTransform D m hm K s bs d g q) t := by
  apply L.quotientFieldGraphRationalFamily_transform D m hm K (s.get t) (bs t) d
    (toUnit kTest ≫ g)
  rw [← L.quotientFieldFlagClassifier_stage,
    ← L.quotientFieldFlagClassifier_stage,
    L.quotientFieldFlagRationalFamily_classifier,
    L.quotientFieldFlagRationalFamily_classifier,
    L.quotientFieldFlagClassTransform_classifier]
  simp only [Category.assoc]
  rw [L.quotientFieldFiniteFlagTransform_component,← Category.assoc,comp_lift]

/-- Every rational point of the whole stabilizer preserves each extracted stage. -/
theorem quotientFieldFlagStabilizer_rational_preserves
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : SpecPoint ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q)
    (d : Bool) (t : Fin s.length) :
    (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
      (rationalOperator (L.quotientFieldFlagOperator D m hm K kTest
        (toUnit kTest ≫ (a ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) ≫
          L.quotientFieldAmbientConnectedInclusion D m hm K) d)) =
      L.quotientFieldFlagRationalSubspace D m hm K s bs q t := by
  let i := L.quotientFieldFlagStabilizerInclusion D m hm K s bs q
  have hfix := (L.quotientFieldFlagStabilizer_fixed_class_iff D m hm K s bs q (a ≫ i)).mp
    (by
      refine ⟨a,rfl,?_⟩
      intro b hb
      letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
      exact (cancel_mono i).mp hb)
  rw [toUnit_unit,L.quotientFieldFlagClassPullback_id] at hfix
  have hd : L.quotientFieldFlagClassTransform D m hm K s bs d
      ((a ≫ i) ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q = q := by
    cases d
    · exact hfix
    · exact (L.quotientFieldFlagClassTransform_fixed_inverse_iff D m hm K s bs _ q).mpr hfix
  have he := L.quotientFieldFlagRationalSubspace_transform D m hm K s bs d
    ((a ≫ i) ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q t
  rw [hd] at he
  exact he

/-- The same reduced connected component inherits both rational preservation equations. -/
theorem quotientFieldFlagStabilizerConnected_rational_preserves
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : SpecPoint ⟶ L.quotientFieldFlagStabilizerConnectedObject D m hm K s bs q)
    (d : Bool) (t : Fin s.length) :
    (L.quotientFieldFlagRationalSubspace D m hm K s bs q t).map
      (rationalOperator (L.quotientFieldFlagOperator D m hm K kTest
        (toUnit kTest ≫ (a ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K s bs q) ≫
          L.quotientFieldAmbientConnectedInclusion D m hm K) d)) =
      L.quotientFieldFlagRationalSubspace D m hm K s bs q t := by
  have h := L.quotientFieldFlagStabilizer_rational_preserves D m hm K s bs q
    (a ≫ L.quotientFieldFlagStabilizerConnectedToWhole D m hm K s bs q) d t
  simpa only [quotientFieldFlagStabilizerConnectedInclusion,Category.assoc] using h

end LocalDensityMass.BasedLattice
