import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterDefectDescent
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphAtlasTriple
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeChartRecovery

/-! Closed incidence in pairs of graph charts of possibly different ranks. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)

/-- Finite incidence coefficients, in the receiving basis. -/
def incidenceMatrix {T : Type u} [CommRing T] [Algebra k T]
    (A : Matrix J I T) (B : Matrix J' I' T) : Matrix J' I T :=
  fun j i => (((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k T)) * frame A) (Sum.inr j) i -
    ∑ l, B j l * ((((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k T)) * frame A) (Sum.inl l) i)

/-- These are precisely quotient-after-embedding coefficients in same tensor carrier. -/
theorem incidenceMatrix_coefficient {T : Type u} [CommRing T] [Algebra k T]
    (A : Matrix J I T) (B : Matrix J' I' T) (j : J') (i : I) :
    incidenceMatrix b c A B j i = scalarQuotient c T B (scalarEmbedding b T A (Pi.single i 1)) j := by
  have hm := LinearMap.toMatrix_mulVec_repr (b.baseChange T) (c.baseChange T)
    LinearMap.id (scalarEmbedding b T A (Pi.single i 1))
  rw [← basisChange_matrix b c T] at hm
  change (((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k T))).mulVec
    ((b.baseChange T).equivFun ((b.baseChange T).equivFun.symm (embedding A (Pi.single i 1)))) = _ at hm
  rw [LinearEquiv.apply_symm_apply,LinearMap.id_apply] at hm
  have he : (c.baseChange T).repr (scalarEmbedding b T A (Pi.single i 1)) =
      fun t => ((((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k T))) * frame A) t i := by
    calc
      _ = _ := hm.symm
      _ = _ := by rw [← frame_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_single_one]; rfl
  simp only [scalarQuotient,LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.equivFun_apply,
    quotient,he]
  rfl

/-- Vanishing is inclusion of entire scalar graph submodules, over every algebra. -/
theorem incidence_iff {T : Type u} [CommRing T] [Algebra k T]
    (A : Matrix J I T) (B : Matrix J' I' T) :
    (∀ j i, incidenceMatrix b c A B j i = 0) ↔ scalarGraph b T A ≤ scalarGraph c T B := by
  let f := (scalarQuotient c T B).comp (scalarEmbedding b T A)
  have hf : (∀ j i, incidenceMatrix b c A B j i = 0) ↔ f = 0 := by
    constructor
    · intro h
      apply (Pi.basisFun T I).ext
      intro i
      funext j
      simpa only [f,Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.zero_apply,Pi.zero_apply] using
        (incidenceMatrix_coefficient b c A B j i).symm.trans (h j i)
    · intro h j i
      rw [incidenceMatrix_coefficient]
      exact congrArg (fun q : (I → T) →ₗ[T] (J' → T) => q (Pi.single i 1) j) h
  rw [hf,← scalarEmbedding_range,← scalarQuotient_ker]
  constructor
  · intro h z hz
    obtain ⟨x,rfl⟩ := hz
    exact congrArg (fun q : (I → T) →ₗ[T] (J' → T) => q x) h
  · intro h
    apply LinearMap.ext
    intro x
    exact h ⟨x,rfl⟩

/-- Ring-map evaluation of the finite equations, no tensor-product Gamma formula. -/
theorem incidenceMatrix_map {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (a : R →ₐ[k] S) (A : Matrix J I R) (B : Matrix J' I' R) :
    (incidenceMatrix b c A B).map a = incidenceMatrix b c (A.map a) (B.map a) := by
  have hc : ((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k R)).map a =
      (LinearMap.toMatrix b c LinearMap.id).map (algebraMap k S) := by
    ext i j
    exact a.commutes _
  have hf : (frame A).map a = frame (A.map a) := by
    ext t i
    cases t with
    | inl l =>
      change a ((1 : Matrix I I R) l i) = (1 : Matrix I I S) l i
      simp [Matrix.one_apply]
    | inr l => rfl
  ext j i
  simp only [incidenceMatrix,Matrix.map_apply,map_sub,map_sum,map_mul]
  have he : ((((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k R))) * frame A).map a =
      (((LinearMap.toMatrix b c LinearMap.id).map (algebraMap k R))).map a * (frame A).map a := Matrix.map_mul
  rw [hc,hf] at he
  exact congrArg (fun Q : Matrix (I' ⊕ J') I S => Q (Sum.inr j) i -
    ∑ l, a (B j l) * Q (Sum.inl l) i) he

/-- Whole incidence is invariant under any equal graph families in either basis. -/
theorem incidence_congr {T : Type u} [CommRing T] [Algebra k T]
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (A A' : Matrix J I T) (B B' : Matrix J' I' T)
    (hA : scalarGraph b T A = scalarGraph b' T A')
    (hB : scalarGraph c T B = scalarGraph c' T B') :
    (∀ j i, incidenceMatrix b c A B j i = 0) ↔
      (∀ j i, incidenceMatrix b' c' A' B' j i = 0) := by
  rw [incidence_iff,incidence_iff,hA,hB]

attribute [local instance] Over.cartesianMonoidalCategory
open AffineEtaleReduction CartesianMonoidalCategory

/-- The product of the two OLD affine charts. -/
abbrev incidenceProduct : Over (NaiveOrthogonal.Base (A := k)) :=
  MonoidalCategory.tensorObj (object k I J) (object k I' J')

theorem incidenceProduct_affine : IsAffine (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).left := by
  letI : IsAffine (object k I J).left := by change IsAffine (Spec (CommRingCat.of (MvPolynomial (J × I) k))); infer_instance
  letI : IsAffine (object k I' J').left := by change IsAffine (Spec (CommRingCat.of (MvPolynomial (J' × I') k))); infer_instance
  exact AffineKernelCharacterDefectDescent.product_affine _ _
attribute [local instance] incidenceProduct_affine

/-- Universal finite coefficients in Gamma of the chart product. -/
def incidenceUniversal : Matrix J' I (NaiveOrthogonal.globalRing
    (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))) :=
  incidenceMatrix b c (coordinates (fst _ _)) (coordinates (snd _ _))

/-- Exact evaluation along every Scheme map to the product. -/
theorem incidenceUniversal_evaluation (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :
    (incidenceUniversal b c).map (NaiveOrthogonal.globalPullback p) =
      incidenceMatrix b c (coordinates (p ≫ fst _ _)) (coordinates (p ≫ snd _ _)) := by
  rw [coordinates_precompose,coordinates_precompose]
  exact incidenceMatrix_map b c _ _ _

/-- The whole finite incidence ideal. No radical or pointwise replacement. -/
def incidenceIdeal : Ideal (NaiveOrthogonal.globalRing
    (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))) :=
  Ideal.span (Set.range (fun ji : J' × I => incidenceUniversal b c ji.1 ji.2))

theorem incidenceIdeal_le_ker_iff (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :
    incidenceIdeal b c ≤ RingHom.ker (NaiveOrthogonal.globalPullback p).toRingHom ↔
    scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates (p ≫ fst _ _)) ≤
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates (p ≫ snd _ _)) := by
  rw [← incidence_iff,incidenceIdeal,Ideal.span_le]
  have he := incidenceUniversal_evaluation b c X p
  constructor
  · intro h j i
    have hz := h (Set.mem_range_self (j,i))
    exact (congrArg (fun Q : Matrix J' I (NaiveOrthogonal.globalRing X) => Q j i) he).symm.trans hz
  · intro h z hz
    obtain ⟨⟨j,i⟩,rfl⟩ := hz
    exact (congrArg (fun Q : Matrix J' I (NaiveOrthogonal.globalRing X) => Q j i) he).trans (h j i)

/-- The entire closed incidence scheme in the OLD chart product. -/
abbrev incidenceObject := affine (A := k) (NaiveOrthogonal.globalRing
    (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) ⧸ incidenceIdeal b c)

def incidenceInclusion : incidenceObject b c ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J') :=
  affineMap (Ideal.Quotient.mkₐ k (incidenceIdeal b c)) ≫ (ComponentAffine.globalIso _).inv

theorem incidenceInclusion_closed : IsClosedImmersion (incidenceInclusion b c).left := by
  letI : IsClosedImmersion (affineMap (Ideal.Quotient.mkₐ k (incidenceIdeal b c))).left :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  letI : IsClosedImmersion (ComponentAffine.globalIso (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))).inv.left := by
    change IsClosedImmersion (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).left.isoSpec.inv
    infer_instance
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem incidenceInclusion_mono : Mono (incidenceInclusion b c) := by
  letI := incidenceInclusion_closed b c
  haveI : Mono (incidenceInclusion b c).left := inferInstance
  apply (Over.forget _).mono_of_mono_map
  change Mono (incidenceInclusion b c).left
  infer_instance

/-- Every Scheme has UNIQUE whole incidence lift iff entire scalar graph inclusion. -/
theorem incidence_lift_iff (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :
    (∃! q : X ⟶ incidenceObject b c, q ≫ incidenceInclusion b c = p) ↔
    scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates (p ≫ fst _ _)) ≤
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates (p ≫ snd _ _)) := by
  rw [← incidenceIdeal_le_ker_iff]
  let P := incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')
  let R := NaiveOrthogonal.globalRing P
  let I0 := incidenceIdeal b c
  let f := NaiveOrthogonal.globalPullback p
  let π := Ideal.Quotient.mkₐ k I0
  letI := incidenceInclusion_mono b c
  constructor
  · rintro ⟨q,hq,_⟩
    let ψ := NaiveOrthogonal.affineOverHomEquiv (R ⧸ I0) X q
    have hc : f = ψ.comp π := by
      change NaiveOrthogonal.globalPullback p = ψ.comp π
      rw [← RepresentationProjectiveCharts.globalIso_coordinates P p,← hq,
        incidenceInclusion,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
        SmoothSchemeCenterFactorization.coordinates_postcompose]
    intro z hz
    change f z = 0
    rw [hc,AlgHom.comp_apply,show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
  · intro hf
    let ψ := Ideal.Quotient.liftₐ I0 f (fun z hz => hf hz)
    let q := (NaiveOrthogonal.affineOverHomEquiv (R ⧸ I0) X).symm ψ
    have hq : q ≫ incidenceInclusion b c = p := by
      apply (cancel_mono (ComponentAffine.globalIso P).hom).mp
      dsimp only [P]
      simp only [incidenceInclusion,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
      rw [SmoothSchemeCenterFactorization.coordinates_postcompose,Equiv.apply_symm_apply]
      rw [RepresentationProjectiveCharts.globalIso_coordinates]
      change ψ.comp π = f
      ext z
      rfl
    refine ⟨q,hq,?_⟩
    intro z hz
    exact (cancel_mono (incidenceInclusion b c)).mp (hz.trans hq.symm)

/-- Two chart descriptions of the same two glued families have the same whole incidence relation. -/
theorem incidence_glued_compatible (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    (∃! z : X ⟶ incidenceObject b c, z ≫ incidenceInclusion b c = p) ↔
      (∃! z : X ⟶ incidenceObject b' c', z ≫ incidenceInclusion b' c' = q) := by
  rw [incidence_lift_iff,incidence_lift_iff,
    (basisGluedChart_eq_iff X b b' _ _).mp hb,(basisGluedChart_eq_iff X c c' _ _).mp hc]

/-- Incidence survives every scheme pullback through its finite equations. -/
theorem incidence_precompose {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : Y ⟶ X) (p : X ⟶ object k I J) (q : X ⟶ object k I' J')
    (h : scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates p) ≤
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates q)) :
    scalarGraph b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ p)) ≤
      scalarGraph c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) := by
  apply (incidence_iff b c _ _).mp
  have hz := (incidence_iff b c _ _).mpr h
  have he := incidenceMatrix_map b c (NaiveOrthogonal.globalPullback f) (coordinates p) (coordinates q)
  rw [coordinates_precompose,coordinates_precompose]
  intro j i
  exact (congrArg (fun Q : Matrix J' I (NaiveOrthogonal.globalRing Y) => Q j i) he).symm.trans
    (by change NaiveOrthogonal.globalPullback f (incidenceMatrix b c (coordinates p) (coordinates q) j i) = 0; rw [hz,map_zero])

/-- Applying the same injective operator preserves and reflects whole inclusion. -/
theorem graph_image_le_iff {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]
    (U W : Submodule T M) (f : Module.End T M) (hf : Function.Injective f) :
    U.map f ≤ W.map f ↔ U ≤ W := by
  constructor
  · intro h z hz
    obtain ⟨w,hw,he⟩ := h ⟨z,hz,rfl⟩
    exact hf he ▸ hw
  · intro h z hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,h hw,rfl⟩

/-- Subspace inclusion gives entire scalar inclusion, including empty tests/zero rings. -/
theorem scalarInclusion_mono (W U : Submodule k V) (h : W ≤ U)
    (T : Type u) [CommRing T] [Algebra k T] :
    LinearMap.range (AlgebraTensorModule.lTensor T T W.subtype) ≤
      LinearMap.range (AlgebraTensorModule.lTensor T T U.subtype) := by
  rintro z ⟨w,rfl⟩
  refine ⟨AlgebraTensorModule.lTensor T T (Submodule.inclusion h) w,?_⟩
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul t w => rfl

/-- Standard Iso construction from two whole regular maps fixing Mono projections. -/
def incidenceIsoOfProjections {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ X) (p : X ⟶ Z) (q : Y ⟶ Z) [Mono p] [Mono q]
    (hf : f ≫ q = p) (hg : g ≫ p = q) : X ≅ Y where
  hom := f
  inv := g
  hom_inv_id := maps_inverse_of_mono_projection f g p q hf hg
  inv_hom_id := maps_inverse_of_mono_projection g f q p hg hf

/-- Standard regular composition equality detected by same Mono projection. -/
theorem incidenceCompositionOfProjections {C : Type*} [Category C] {X Y Z B : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (p : X ⟶ B) (q : Y ⟶ B) (r : Z ⟶ B) [Mono r]
    (hf : f ≫ q = p) (hg : g ≫ r = q) (hh : h ≫ r = p) : f ≫ g = h := by
  apply (cancel_mono r).mp
  rw [Category.assoc,hg,hf,hh]

/-- Whole restriction of closed chart incidence to an arbitrary regular parameter. -/
abbrev incidenceRestriction (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :=
  pullback (incidenceInclusion b c) p

/-- Pullback projection is Mono, retaining the whole closed incidence scheme. -/
theorem incidenceRestriction_mono (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :
    Mono (pullback.snd (incidenceInclusion b c) p) := by
  letI := incidenceInclusion_mono b c
  infer_instance

/-- Equal glued families give UNIQUE whole regular comparison of restrictions. -/
theorem incidenceRestriction_map_exists (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    ∃! t : incidenceRestriction b c X p ⟶ incidenceRestriction b' c' X q,
      t ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let Y := incidenceRestriction b c X p
  let f : Y ⟶ X := pullback.snd _ _
  letI := incidenceInclusion_mono b c
  letI := incidenceRestriction_mono b' c' X q
  have hs : ∃! z : Y ⟶ incidenceObject b c, z ≫ incidenceInclusion b c = f ≫ p := by
    refine ⟨pullback.fst _ _,pullback.condition,?_⟩
    intro z hz
    exact (cancel_mono (incidenceInclusion b c)).mp (hz.trans pullback.condition.symm)
  have hb' : ((f ≫ p) ≫ fst _ _) ≫ basisGluedChartOver b =
      ((f ≫ q) ≫ fst _ _) ≫ basisGluedChartOver b' := by
    simpa only [Category.assoc] using congrArg (fun z => f ≫ z) hb
  have hc' : ((f ≫ p) ≫ snd _ _) ≫ basisGluedChartOver c =
      ((f ≫ q) ≫ snd _ _) ≫ basisGluedChartOver c' := by
    simpa only [Category.assoc] using congrArg (fun z => f ≫ z) hc
  obtain ⟨z,hz,_⟩ := (incidence_glued_compatible b c Y b' c' (f ≫ p) (f ≫ q) hb' hc').mp hs
  refine ⟨pullback.lift z f hz,pullback.lift_snd _ _ _,?_⟩
  intro t ht
  exact (cancel_mono (pullback.snd (incidenceInclusion b' c') q)).mp
    (ht.trans (pullback.lift_snd _ _ _).symm)

/-- Regular comparison between the same entire restricted incidence objects. -/
def incidenceRestrictionMap (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    incidenceRestriction b c X p ⟶ incidenceRestriction b' c' X q :=
  (incidenceRestriction_map_exists b c X b' c' p q hb hc).choose

theorem incidenceRestrictionMap_fac (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    incidenceRestrictionMap b c X b' c' p q hb hc ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (incidenceRestriction_map_exists b c X b' c' p q hb hc).choose_spec.1

/-- Both regular comparisons are inverse arrows over same parameter scheme. -/
def incidenceRestrictionIso (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    incidenceRestriction b c X p ≅ incidenceRestriction b' c' X q := by
    letI := incidenceRestriction_mono b c X p
    letI := incidenceRestriction_mono b' c' X q
    exact incidenceIsoOfProjections
      (incidenceRestrictionMap b c X b' c' p q hb hc)
      (incidenceRestrictionMap b' c' X b c q p hb.symm hc.symm)
      (pullback.snd (incidenceInclusion b c) p) (pullback.snd (incidenceInclusion b' c') q)
      (incidenceRestrictionMap_fac b c X b' c' p q hb hc)
      (incidenceRestrictionMap_fac b' c' X b c q p hb.symm hc.symm)

/-- Both whole inverse comparison arrows fix same parameter projection. -/
theorem incidenceRestrictionIso_projections (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' : Basis (I ⊕ J) k V) (c' : Basis (I' ⊕ J') k V)
    (p q : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c') :
    (incidenceRestrictionIso b c X b' c' p q hb hc).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (incidenceRestrictionIso b c X b' c' p q hb hc).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨incidenceRestrictionMap_fac b c X b' c' p q hb hc,
    incidenceRestrictionMap_fac b' c' X b c q p hb.symm hc.symm⟩

/-- Regular restriction comparisons satisfy the cocycle over same parameter scheme. -/
theorem incidenceRestrictionMap_cocycle (X : Over (NaiveOrthogonal.Base (A := k)))
    (b' b'' : Basis (I ⊕ J) k V) (c' c'' : Basis (I' ⊕ J') k V)
    (p q r : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J'))
    (hb : (p ≫ fst _ _) ≫ basisGluedChartOver b = (q ≫ fst _ _) ≫ basisGluedChartOver b')
    (hc : (p ≫ snd _ _) ≫ basisGluedChartOver c = (q ≫ snd _ _) ≫ basisGluedChartOver c')
    (hb' : (q ≫ fst _ _) ≫ basisGluedChartOver b' = (r ≫ fst _ _) ≫ basisGluedChartOver b'')
    (hc' : (q ≫ snd _ _) ≫ basisGluedChartOver c' = (r ≫ snd _ _) ≫ basisGluedChartOver c'') :
    incidenceRestrictionMap b c X b' c' p q hb hc ≫
      incidenceRestrictionMap b' c' X b'' c'' q r hb' hc' =
        incidenceRestrictionMap b c X b'' c'' p r (hb.trans hb') (hc.trans hc') := by
  letI := incidenceRestriction_mono b'' c'' X r
  exact incidenceCompositionOfProjections _ _ _ _ _ _
    (incidenceRestrictionMap_fac b c X b' c' p q hb hc)
    (incidenceRestrictionMap_fac b' c' X b'' c'' q r hb' hc')
    (incidenceRestrictionMap_fac b c X b'' c'' p r (hb.trans hb') (hc.trans hc'))

end LocalDensityMass.SubspaceGraphChart
