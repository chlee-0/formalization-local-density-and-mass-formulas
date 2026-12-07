import LocalDensityMass.Foundations.FlagVarieties.Families.FlagRationalFixedness
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveAmbientValuative

/-! Valuation-ring graph extensions in the same flag charts.
No properness/projectivity or fixed-point theorem is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A normalized row entry is the row-replacement determinant ratio. -/
theorem vecMul_inv_eq_updateRow_div {K : Type u} [Field K]
    (B : Matrix I I K) (hB : IsUnit B.det) (v : I → K) (i : I) :
    Matrix.vecMul v B⁻¹ i = (B.updateRow i v).det / B.det := by
  let c := Matrix.vecMul v B⁻¹
  have hc : (∑ a, c a • B a) = v := by
    rw [← Matrix.vecMul_eq_sum]
    change Matrix.vecMul (Matrix.vecMul v B⁻¹) B = v
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul B hB,Matrix.vecMul_one]
  have hd := Matrix.det_updateRow_sum B i c
  rw [hc] at hd
  exact (eq_div_iff (isUnit_iff_ne_zero.mp hB)).mpr hd.symm

/-- A maximal row minor gives integral graph coefficients over every valuation ring.
The proof includes empty blocks and uses no discrete or Noetherian valuation hypothesis. -/
theorem valuation_graph_normalization {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (A : Matrix J I K) :
    ∃ (σ : Equiv.Perm (I ⊕ J)) (C : Matrix J I R),
      IsUnit (pivot (permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K)) A).det ∧
      C.map (algebraMap R K) = transform (permutedMatrix σ 1) A := by
  classical
  let a := ValuationRing.valuation R K
  let d := fun f : I → I ⊕ J => ((frame A).submatrix f id).det
  letI : Nonempty (I → I ⊕ J) := ⟨Sum.inl⟩
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image Finset.univ (fun f : I → I ⊕ J => a (d f)) Finset.univ_nonempty
  have hd0 : d Sum.inl = 1 := by change (1 : Matrix I I K).det = 1; exact Matrix.det_one
  have hfn : d f ≠ 0 := by
    intro hz
    have h := hmax Sum.inl (Finset.mem_univ _)
    rw [hz,hd0,map_zero,map_one] at h
    exact zero_ne_one (le_antisymm zero_le h)
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact hfn (Matrix.det_zero_of_row_eq hn (by funext t; exact congrArg (fun z => frame A z t) hij))
  obtain ⟨σ,hσ⟩ := exists_permutation_extending f hfi
  let B := (frame A).submatrix f id
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hfn
  have hm : permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K) * frame A =
      (frame A).submatrix σ id := by
    ext x y
    change (∑ z, (1 : Matrix (I ⊕ J) (I ⊕ J) K) (σ x) z * frame A z y) = _
    exact congrArg (fun T : Matrix (I ⊕ J) I K => T (σ x) y) (Matrix.one_mul (frame A))
  have htop : pivot (permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K)) A = B := by
    unfold pivot
    rw [hm]
    ext i j
    exact congrArg (fun z => frame A z j) (hσ i)
  have hint (j : J) (i : I) :
      ∃ r : R, algebraMap R K r = transform (permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K)) A j i := by
    let v := frame A (σ (Sum.inr j))
    have hrow : transform (permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K)) A j i =
        Matrix.vecMul v B⁻¹ i := by
      rw [transform,htop]
      change ((permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K) * frame A).submatrix Sum.inr id * B⁻¹) j i = _
      rw [hm]
      rfl
    have hup : B.updateRow i v = (frame A).submatrix (Function.update f i (σ (Sum.inr j))) id := by
      ext x y
      change (Function.update (fun x => fun y => B x y) i v) x y = frame A ((Function.update f i (σ (Sum.inr j))) x) y
      by_cases hx : x = i
      · subst x
        rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne hx,Function.update_of_ne hx]
        rfl
    rw [hrow,vecMul_inv_eq_updateRow_div B hB v i,hup]
    apply (ValuationRing.mem_integer_iff R K _).mp
    change a (d (Function.update f i (σ (Sum.inr j))) / d f) ≤ 1
    rw [Valuation.map_div]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero a).mpr hfn))).mpr
      (hmax _ (Finset.mem_univ _))
  choose C hC using hint
  refine ⟨σ,C,by rw [htop]; exact hB,?_⟩
  ext j i
  exact hC j i


variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The old graph point at exact coefficient-ring coordinates. -/
def normalizedPoint {R : Type u} [CommRing R] [Algebra k R] (C : Matrix J I R) :
    NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J :=
  point _ (C.map (NaiveOrthogonal.affineGlobalEquiv (A := k) R).symm)

/-- Section-ring normalization recovers every coefficient, including empty blocks. -/
theorem normalizedPoint_coordinates {R : Type u} [CommRing R] [Algebra k R] (C : Matrix J I R) :
    (coordinates (normalizedPoint (k := k) C)).map
      (NaiveOrthogonal.affineGlobalEquiv (A := k) R) = C := by
  rw [normalizedPoint,point_coordinates]
  ext j i
  exact (NaiveOrthogonal.affineGlobalEquiv (A := k) R).apply_symm_apply _

/-- Equality after the section-ring Iso gives equality of whole old glued chart maps. -/
theorem basisGluedChart_eq_of_normalized_graph {R : Type u} [CommRing R] [Algebra k R]
    (b c : Basis (I ⊕ J) k V)
    (p q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : scalarGraph b R ((coordinates p).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) =
      scalarGraph c R ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R))) :
    p ≫ basisGluedChartOver b = q ≫ basisGluedChartOver c := by
  apply (basisGluedChart_eq_iff _ b c p q).mpr
  exact le_antisymm
    (scalarGraph_le_reflect (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) R).injective b c _ _ h.le)
    (scalarGraph_le_reflect (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
      (NaiveOrthogonal.affineGlobalEquiv (A := k) R).injective c b _ _ h.ge)

/-- Every field graph chart has a whole valuative extension into a coordinate-permuted
chart of the same glued graph Scheme. -/
theorem valuation_chart_extension {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]
    (b : Basis (I ⊕ J) k V) (p : NaiveOrthogonal.affineTest (A := k) K ⟶ object k I J) :
    ∃ (σ : Equiv.Perm (I ⊕ J)) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
      (AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom k R K) ≫ q) ≫
        basisGluedChartOver (permutationBasis b σ) = p ≫ basisGluedChartOver b := by
  let A := (coordinates p).map (NaiveOrthogonal.affineGlobalEquiv (A := k) K)
  obtain ⟨σ,C,hu,hC⟩ := valuation_graph_normalization (R := R) A
  let f : NaiveOrthogonal.affineTest (A := k) K ⟶ NaiveOrthogonal.affineTest (A := k) R :=
    AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom k R K)
  let q := normalizedPoint (k := k) C
  have hq : (coordinates (f ≫ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) K) =
      C.map (algebraMap R K) := by
    rw [affineChartMatrix_precompose,normalizedPoint_coordinates,AffineEtaleReduction.coordinates_affineMap]
    rfl
  have hm : (basisMatrix b (permutationBasis b σ)).map (algebraMap k K) =
      permutedMatrix σ (1 : Matrix (I ⊕ J) (I ⊕ J) K) := by
    rw [basisMatrix_permutation]
    have hb : basisMatrix b b = (1 : Matrix (I ⊕ J) (I ⊕ J) k) := LinearMap.toMatrix_id b
    rw [hb,permutedMatrix_map,Matrix.map_one] <;> simp only [map_zero,map_one]
  refine ⟨σ,q,?_⟩
  change (f ≫ q) ≫ basisGluedChartOver (permutationBasis b σ) = p ≫ basisGluedChartOver b
  apply basisGluedChart_eq_of_normalized_graph
  rw [hq,hC]
  have he := scalarGraph_basis_change b (permutationBasis b σ) K A (by rw [hm]; exact hu)
  rw [hm] at he
  exact he.symm

/-- Every field-valued point of the same glued graph lies in one whole old chart. -/
theorem basisGlued_field_chart {K : Type u} [Field K] [Algebra k K]
    (p : NaiveOrthogonal.affineTest (A := k) K ⟶ basisGluedOver (k := k) (I := I) (J := J) (V := V)) :
    ∃ (b : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) K ⟶ object k I J),
      q ≫ basisGluedChartOver b = p := by
  obtain ⟨b,y,hy⟩ := basisGluedChart_jointly_surjective (p.left (IsLocalRing.closedPoint K))
  letI : Subsingleton (NaiveOrthogonal.affineTest (A := k) K).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  letI := basisGluedChart_open b
  have hr : Set.range p.left ⊆ Set.range (basisGluedChart b) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨y,hy.trans (congrArg p.left (Subsingleton.elim _ _))⟩
  let q := IsOpenImmersion.lift (basisGluedChart b) p.left hr
  have hq : q ≫ basisGluedChart b = p.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b,Over.homMk q ?_,Over.OverMorphism.ext hq⟩
  rw [← basisGluedChart_base b,← Category.assoc,hq]
  exact p.w

/-- UNIQUE whole extension into the same graph Scheme over every valuation ring. -/
theorem basisGlued_valuation_extension {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]
    (p : NaiveOrthogonal.affineTest (A := k) K ⟶ basisGluedOver (k := k) (I := I) (J := J) (V := V)) :
    ∃! l : NaiveOrthogonal.affineTest (A := k) R ⟶ basisGluedOver (k := k) (I := I) (J := J) (V := V),
      AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom k R K) ≫ l = p := by
  obtain ⟨b,q,hq⟩ := basisGlued_field_chart p
  obtain ⟨σ,r,hr⟩ := valuation_chart_extension (R := R) b q
  let l := r ≫ basisGluedChartOver (permutationBasis b σ)
  have hl : AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom k R K) ≫ l = p :=
    (Category.assoc _ _ _).symm.trans (hr.trans hq)
  refine ⟨l,hl,?_⟩
  intro l' hl'
  apply Over.OverMorphism.ext
  letI : IsReduced (NaiveOrthogonal.affineTest (A := k) R).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  letI := basisGluedBase_separated (k := k) (I := I) (J := J) (V := V)
  let f : NaiveOrthogonal.affineTest (A := k) K ⟶ NaiveOrthogonal.affineTest (A := k) R :=
    AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom k R K)
  letI : IsDominant f.left := RepresentationProjectiveCharts.fractionFieldSpec_dominant (R := R) (K := K)
  apply ext_of_isDominant_of_isSeparated (basisGluedBase (k := k) (I := I) (J := J) (V := V))
    (l'.w.trans l.w.symm) f.left
  exact congrArg (fun z => z.left) (hl'.trans hl.symm)

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.ReducedOrbitClosure
/-- A dominant generic test into a whole closed receiver extends through that receiver
when the source is reduced. The receiver need not be reduced. -/
theorem unique_factor_of_dominant_test {N X T Y : Scheme.{u}} [IsReduced X]
    (j : N ⟶ Y) [IsClosedImmersion j] (f : X ⟶ Y) (g : T ⟶ X) [IsDominant g]
    (p : T ⟶ N) (hp : g ≫ f = p ≫ j) :
    ∃! a : X ⟶ N, a ≫ j = f := by
  have hsub : Set.range f ⊆ (j.ker.support : Set Y) := by
    rw [Scheme.Hom.support_ker]
    have hi : Set.range g ⊆ f ⁻¹' closure (Set.range j) := by
      rintro _ ⟨x,rfl⟩
      apply subset_closure
      exact ⟨p x,congrArg (fun z : T ⟶ Y => z x) hp.symm⟩
    have hc := closure_minimal hi ((isClosed_closure : IsClosed (closure (Set.range j))).preimage f.continuous)
    have hd : closure (Set.range g) = Set.univ := (IsDominant.denseRange (f := g)).closure_range
    rw [hd] at hc
    rintro _ ⟨x,rfl⟩
    exact hc (Set.mem_univ x)
  let a := IsClosedImmersion.lift j f (ideal_le_ker f j.ker hsub)
  have ha : a ≫ j = f := IsClosedImmersion.lift_fac _ _ _
  refine ⟨a,ha,?_⟩
  intro b hb
  exact (cancel_mono j).mp (hb.trans ha.symm)
end LocalDensityMass.ReducedOrbitClosure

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
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
  quotientFieldFlagStabilizerConnectedGroup
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The same whole flag Scheme has UNIQUE valuative extensions.
No discrete/Noetherian valuation hypothesis, projectivity or supplied extension data is used. -/
theorem quotientFieldFiniteFlag_valuation_extension {R B : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [Algebra K R]
    [Field B] [Algebra R B] [IsFractionRing R B] [Algebra K B] [IsScalarTower K R B]
    (p : NaiveOrthogonal.affineTest (A := K) B ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃! l : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom K R B) ≫ l = p := by
  let f : NaiveOrthogonal.affineTest (A := K) B ⟶ NaiveOrthogonal.affineTest (A := K) R :=
    AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom K R B)
  let j := L.quotientFieldFiniteFlagInclusion D m hm K s
  have hx (i : Fin s.length) :
      ∃ l : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldFiniteFlagGraph D m hm K s i,
        f ≫ l = (p ≫ j) ≫ CategoryTheory.Limits.Pi.π _ i := by
    exact (SubspaceGraphChart.basisGlued_valuation_extension (R := R) ((p ≫ j) ≫ CategoryTheory.Limits.Pi.π _ i)).exists
  choose ls hls using hx
  let q : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s :=
    CategoryTheory.Limits.Pi.lift ls
  have hq : f ≫ q = p ≫ j := by
    apply CategoryTheory.Limits.Pi.hom_ext
    intro i
    rw [Category.assoc,CategoryTheory.Limits.Pi.lift_comp_π]
    exact hls i
  letI : IsClosedImmersion j.left := L.quotientFieldFiniteFlagInclusion_closed D m hm K s
  letI : Mono j := Over.mono_of_mono_left _
  letI : IsReduced (NaiveOrthogonal.affineTest (A := K) R).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  letI : IsDominant f.left := RepresentationProjectiveCharts.fractionFieldSpec_dominant (R := R) (K := B)
  obtain ⟨a,ha,_⟩ := ReducedOrbitClosure.unique_factor_of_dominant_test j.left q.left f.left p.left
    (congrArg (fun z => z.left) hq)
  have hab : a ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom =
      (NaiveOrthogonal.affineTest (A := K) R).hom := by
    rw [← j.w,← Category.assoc,ha]
    exact q.w
  let l : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := Over.homMk a hab
  have hlj : l ≫ j = q := Over.OverMorphism.ext ha
  have hl : f ≫ l = p := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hlj,hq]
  refine ⟨l,hl,?_⟩
  intro l' hl'
  apply Over.OverMorphism.ext
  letI := L.quotientFieldFiniteFlag_separated D m hm K s
  apply ext_of_isDominant_of_isSeparated (L.quotientFieldFiniteFlagSpace D m hm K s).hom
    (l'.w.trans l.w.symm) f.left
  exact congrArg (fun z => z.left) (hl'.trans hl.symm)


/-- Unique lifts for every valuative square, with an arbitrary bottom base map. -/
theorem quotientFieldFiniteFlag_valuation_square {R B : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field B] [Algebra R B] [IsFractionRing R B]
    (t : Spec (CommRingCat.of R) ⟶ NaiveOrthogonal.Base (A := K))
    (p : Spec (CommRingCat.of B) ⟶ (L.quotientFieldFiniteFlagSpace D m hm K s).left)
    (hp : p ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ t) :
    ∃! l : Spec (CommRingCat.of R) ⟶ (L.quotientFieldFiniteFlagSpace D m hm K s).left,
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ l = p ∧
        l ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom = t := by
  let a : K →+* R := (Spec.preimage t).hom
  letI : Algebra K R := a.toAlgebra
  letI : Algebra K B := Algebra.compHom B a
  letI : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq' rfl
  have ht : (AffineEtaleReduction.affine (A := K) R).hom = t := Spec.map_preimage t
  have hp' : p ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom =
      (AffineEtaleReduction.affine (A := K) B).hom := by
    rw [hp,← ht]
    change Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom ((algebraMap R B).comp a))
    rw [← Spec.map_comp]
    rfl
  let p0 : NaiveOrthogonal.affineTest (A := K) B ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
    Over.homMk p hp'
  obtain ⟨l,hl,hu⟩ := L.quotientFieldFiniteFlag_valuation_extension D m hm K s (R := R) p0
  refine ⟨l.left,⟨congrArg (fun z => z.left) hl,l.w.trans ht⟩,?_⟩
  intro z hz
  let z0 : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
    Over.homMk z (hz.2.trans ht.symm)
  have he : AffineEtaleReduction.affineMap (IsScalarTower.toAlgHom K R B) ≫ z0 = p0 :=
    Over.OverMorphism.ext hz.1
  exact congrArg (fun w => w.left) (hu z0 he)


/-- Closedness of the entire range makes its same image inclusion closed. -/
theorem quotientFieldFlagOrbitScheme_closed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hc : IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left)) :
    IsClosedImmersion (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q).left := by
  letI := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs q
  apply IsClosedImmersion.of_isPreimmersion
  rw [L.quotientFieldFlagOrbitScheme_range]
  exact hc

/-- Every valuative square into a closed orbit has a UNIQUE whole lift. -/
theorem quotientFieldFlagClosedOrbit_valuation_square
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hc : IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left))
    {R B : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field B] [Algebra R B] [IsFractionRing R B]
    (t : Spec (CommRingCat.of R) ⟶ NaiveOrthogonal.Base (A := K))
    (p : Spec (CommRingCat.of B) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left)
    (hp : p ≫ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ t) :
    ∃! l : Spec (CommRingCat.of R) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left,
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ l = p ∧
        l ≫ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom = t := by
  let j := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  let g := Spec.map (CommRingCat.ofHom (algebraMap R B))
  letI : IsClosedImmersion j.left := L.quotientFieldFlagOrbitScheme_closed D m hm K s bs q hc
  have hpj : (p ≫ j.left) ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom = g ≫ t := by
    rw [Category.assoc,j.w]
    exact hp
  obtain ⟨a,ha,hu⟩ := L.quotientFieldFiniteFlag_valuation_square D m hm K s t (p ≫ j.left) hpj
  letI : IsDominant g := RepresentationProjectiveCharts.fractionFieldSpec_dominant (R := R) (K := B)
  obtain ⟨l,hl,_⟩ := ReducedOrbitClosure.unique_factor_of_dominant_test j.left a g p ha.1
  have hlg : g ≫ l = p := by
    apply (cancel_mono j.left).mp
    rw [Category.assoc,hl,ha.1]
  have hlb : l ≫ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom = t := by
    rw [← j.w,← Category.assoc,hl,ha.2]
  refine ⟨l,⟨hlg,hlb⟩,?_⟩
  intro z hz
  apply (cancel_mono j.left).mp
  have hzj : z ≫ j.left = a := hu (z ≫ j.left) ⟨by rw [← Category.assoc,hz.1],by rw [Category.assoc,j.w]; exact hz.2⟩
  exact hzj.trans hl.symm

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The auxiliary maximum orbit has unique lifts in every valuative square.
Closedness is proved internally. No fixed point, properness or projectivity is inferred. -/
theorem quotientFieldBorelProfileFlagMaximumOrbit_valuation_square
    {R B : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field B] [Algebra R B] [IsFractionRing R B]
    (t : Spec (CommRingCat.of R) ⟶ NaiveOrthogonal.Base (A := K))
    (p : Spec (CommRingCat.of B) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left)
    (hp : p ≫ (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ t) :
    ∃! l : Spec (CommRingCat.of R) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left,
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ l = p ∧
        l ≫ (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).hom = t :=
  L.quotientFieldFlagClosedOrbit_valuation_square D m hm K _ bs0 _
    (L.quotientFieldBorelProfileFlagMaximumClass_closed D m hm K bs0) t p hp

end LocalDensityMass.BasedLattice
