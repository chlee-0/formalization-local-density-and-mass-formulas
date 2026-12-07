import LocalDensityMass.Foundations.GroupSchemes.ProjectiveAmbientGeometry
import LocalDensityMass.Foundations.FlatDescent.ProjectiveAmbientScalar
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Coordinate normalization and valuative extensions into the same old ambient.
No Proj or replacement valuative-criterion class is introduced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
variable {k : Type u} [Field k] {n : ℕ}

/-- A nonzero finite fraction-field vector has an integral coordinate-one normalization
for every valuation ring, without a discreteness or noetherian hypothesis. -/
theorem valuation_normalization {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : Fin n → K) (hv : ∃ i, v i ≠ 0) :
    ∃ i : Fin n, ∃ w : Fin n → R, v i ≠ 0 ∧ w i = 1 ∧
      ∀ j, algebraMap R K (w j) = v j / v i := by
  classical
  obtain ⟨i,hi⟩ := hv
  letI : Nonempty (Fin n) := ⟨i⟩
  let a := ValuationRing.valuation R K
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => a (v j)) Finset.univ_nonempty
  have hln : v l ≠ 0 := by
    intro hzero
    have hx := hmax i (Finset.mem_univ i)
    rw [hzero,map_zero] at hx
    have hai : a (v i) ≠ 0 := (map_ne_zero a).mpr hi
    exact hai (le_antisymm hx zero_le)
  have hw : ∀ j, ∃ r : R, algebraMap R K r = v j / v l := by
    intro j
    apply (ValuationRing.mem_integer_iff R K _).mp
    change a (v j / v l) ≤ 1
    rw [Valuation.map_div]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero a).mpr hln))).mpr (hmax j (Finset.mem_univ j))
  choose w hw using hw
  refine ⟨l,w,hln,?_,hw⟩
  apply IsFractionRing.injective R K
  rw [hw,div_self hln,map_one]

/-- OLD normalized chart evaluations agree in the same ambient target. -/
theorem evaluate_ambient_overlap {S : Type u} [CommRing S] [Algebra k S]
    (v : Fin n → S) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) :
    (affineMap (evaluate (k := k) v i hi)).left ≫ targetChartGluedChart i =
      (affineMap (evaluate (k := k) v j hj)).left ≫ targetChartGluedChart j := by
  have hl : ∀ i j (hi : IsUnit (v i)) (hj : IsUnit (v j)),
      affineMap (overlapEvaluation (k := k) v i j hi hj) ≫
        localizationInclusion (k := k) (coordinate i j) = affineMap (evaluate v i hi) := by
    intro i j hi hj
    rw [localizationInclusion,← affineMap_comp]
    congr 1
    apply chartHom_ext
    intro l
    exact (overlapEvaluation_coordinate v i j hi hj l).trans (evaluate_coordinate v i hi l).symm
  have ht : affineMap (overlapEvaluation (k := k) v i j hi hj) ≫
      (overlapSchemeIso (k := k) i j).hom = affineMap (overlapEvaluation v j i hj hi) := by
    rw [overlapSchemeIso,← affineMap_comp,overlapEvaluation_transition]
  have h := congrArg (fun f => (affineMap (overlapEvaluation (k := k) v i j hi hj)).left ≫ f)
    (targetChartGluedChart_overlap (k := k) i j)
  rw [← Category.assoc,← Category.assoc,← Over.comp_left,ht] at h
  have hli := congrArg (fun f => f.left ≫ targetChartGluedChart i) (hl i j hi hj)
  have hlj := congrArg (fun f => f.left ≫ targetChartGluedChart j) (hl j i hj hi)
  exact hli.symm.trans (h.symm.trans hlj)

/-- Every field point lies in a whole OLD chart, including its k-algebra map. -/
theorem targetChartGlued_field_chart {K : Type u} [Field K] [Algebra k K]
    (p : Spec (CommRingCat.of K) ⟶ targetChartGlued (k := k) (n := n))
    (hp : p ≫ targetChartGluedBase = (affine (A := k) K).hom) :
    ∃ i : Fin n, ∃ f : chartRing (k := k) i →ₐ[k] K,
      (affineMap f).left ≫ targetChartGluedChart i = p := by
  obtain ⟨i,y,hy⟩ := targetChartGluedChart_joint (k := k) (p (IsLocalRing.closedPoint K))
  have hr : Set.range p ⊆ Set.range (targetChartGluedChart (k := k) i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨y,hy.trans (congrArg p (Subsingleton.elim _ _))⟩
  let l := IsOpenImmersion.lift (targetChartGluedChart (k := k) i) p hr
  have hl : l ≫ targetChartGluedChart i = p := IsOpenImmersion.lift_fac _ _ _
  let f := (Spec.preimage l).hom
  have hcat : CommRingCat.ofHom (f.comp (algebraMap k (chartRing (k := k) i))) =
      CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp,Spec.map_comp]
    change Spec.map (Spec.preimage l) ≫ (affine (A := k) (chartRing (k := k) i)).hom = (affine (A := k) K).hom
    rw [Spec.map_preimage,← targetChartGluedChart_base,← Category.assoc,hl,hp]
  have hf : f.comp (algebraMap k (chartRing (k := k) i)) = algebraMap k K :=
    congrArg CommRingCat.Hom.hom hcat
  let a : chartRing (k := k) i →ₐ[k] K :=
    { __ := f, commutes' := fun r => congrArg (fun q : k →+* K => q r) hf }
  refine ⟨i,a,?_⟩
  change Spec.map (Spec.preimage l) ≫ targetChartGluedChart i = p
  rw [Spec.map_preimage,hl]

/-- The OLD coordinate-one evaluation retains every literal coordinate. -/
theorem evaluate_coordinate_one {S : Type u} [CommRing S] [Algebra k S]
    (v : Fin n → S) (i : Fin n) (hi : IsUnit (v i)) (hone : v i = 1) (j : Fin n) :
    evaluate (k := k) v i hi (coordinate i j) = v j := by
  rw [evaluate_coordinate]
  have hinv : inverse (v i) hi = 1 :=
    inverse_eq_of_mul _ _ hi (by rw [hone,mul_one])
  change v j * inverse (v i) hi = v j
  rw [hinv,mul_one]

/-- Every fraction-field chart map extends into a possibly different same OLD chart. -/
theorem valuation_chart_extension {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Algebra k R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra k K] [IsScalarTower k R K]
    (i : Fin n) (f : chartRing (k := k) i →ₐ[k] K) :
    ∃ j : Fin n, ∃ g : chartRing (k := k) j →ₐ[k] R,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        (affineMap g).left ≫ targetChartGluedChart j =
          (affineMap f).left ≫ targetChartGluedChart i := by
  let v : Fin n → K := fun t => f (coordinate i t)
  have hvi : v i = 1 := by dsimp [v]; rw [coordinate_self,map_one]
  have hi : IsUnit (v i) := hvi ▸ isUnit_one
  obtain ⟨j,w,hj,hwj,hw⟩ := valuation_normalization (R := R) v ⟨i,by rw [hvi]; exact one_ne_zero⟩
  have hju : IsUnit (v j) := isUnit_iff_ne_zero.mpr hj
  have hwju : IsUnit (w j) := hwj ▸ isUnit_one
  let g := evaluate (k := k) w j hwju
  have hg : (IsScalarTower.toAlgHom k R K).comp g = evaluate (k := k) v j hju := by
    apply chartHom_ext
    intro t
    change algebraMap R K (evaluate (k := k) w j hwju (coordinate j t)) = _
    rw [evaluate_coordinate_one w j hwju hwj,hw,evaluate_coordinate]
    have hinv : inverse (v j) hju = (v j)⁻¹ :=
      inverse_eq_of_mul _ _ hju (mul_inv_cancel₀ hj)
    change v t / v j = v t * inverse (v j) hju
    rw [hinv,div_eq_mul_inv]
  have hf : evaluate (k := k) v i hi = f := by
    apply chartHom_ext
    intro t
    exact evaluate_coordinate_one v i hi hvi t
  refine ⟨j,g,?_⟩
  have he : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (affineMap g).left =
      (affineMap (evaluate (k := k) v j hju)).left := by
    change (affineMap (IsScalarTower.toAlgHom k R K) ≫ affineMap g).left = _
    rw [← affineMap_comp,hg]
  rw [← Category.assoc,he]
  exact (evaluate_ambient_overlap v j i hju hi).trans (by rw [hf])

/-- Whole extension over every valuation ring, with explicit base and generic triangles. -/
theorem targetChartGlued_valuation_extension {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [Algebra k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K] [IsScalarTower k R K]
    (p : Spec (CommRingCat.of K) ⟶ targetChartGlued (k := k) (n := n))
    (hp : p ≫ targetChartGluedBase = (affine (A := k) K).hom) :
    ∃ l : Spec (CommRingCat.of R) ⟶ targetChartGlued (k := k) (n := n),
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = p ∧
        l ≫ targetChartGluedBase = (affine (A := k) R).hom := by
  obtain ⟨i,f,hf⟩ := targetChartGlued_field_chart p hp
  obtain ⟨j,g,hg⟩ := valuation_chart_extension (R := R) i f
  refine ⟨(affineMap g).left ≫ targetChartGluedChart j,hg.trans hf,?_⟩
  rw [Category.assoc,targetChartGluedChart_base]
  exact (affineMap g).w

/-- Fraction-field inclusion is genuinely dominant; no arbitrary algebra-point section. -/
theorem fractionFieldSpec_dominant {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap R K))
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R K)).mpr
  intro r hr
  have hzero : algebraMap R K r = 0 := hr
  have hrzero : r = 0 := (IsFractionRing.injective R K) (hzero.trans (map_zero _).symm)
  rw [hrzero]
  exact Ideal.zero_mem _

/-- Separatedness gives whole uniqueness over every integral fraction-field inclusion. -/
theorem targetChartGlued_valuation_extension_unique {R K : Type u}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (l₁ l₂ : Spec (CommRingCat.of R) ⟶ targetChartGlued (k := k) (n := n))
    (hbase : l₁ ≫ targetChartGluedBase = l₂ ≫ targetChartGluedBase)
    (hgeneric : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l₂) : l₁ = l₂ := by
  letI := targetChartGluedBase_separated (k := k) (n := n)
  letI := fractionFieldSpec_dominant (R := R) (K := K)
  exact ext_of_isDominant_of_isSeparated targetChartGluedBase hbase _ hgeneric

/-- Every valuative square has a UNIQUE whole regular lift, including arbitrary bottom
Spec R→Spec k. The criterion module is not imported or replaced by a new class. -/
theorem targetChartGlued_valuation_square {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (t : Spec (CommRingCat.of R) ⟶ NaiveOrthogonal.Base (A := k))
    (p : Spec (CommRingCat.of K) ⟶ targetChartGlued (k := k) (n := n))
    (hp : p ≫ targetChartGluedBase = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t) :
    ∃! l : Spec (CommRingCat.of R) ⟶ targetChartGlued (k := k) (n := n),
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = p ∧
        l ≫ targetChartGluedBase = t := by
  let a : k →+* R := (Spec.preimage t).hom
  letI : Algebra k R := a.toAlgebra
  letI : Algebra k K := Algebra.compHom K a
  letI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' rfl
  have ht : (affine (A := k) R).hom = t := Spec.map_preimage t
  have hp' : p ≫ targetChartGluedBase = (affine (A := k) K).hom := by
    rw [hp,← ht]
    change Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom ((algebraMap R K).comp a))
    rw [← Spec.map_comp]
    rfl
  obtain ⟨l,hl,hb⟩ := targetChartGlued_valuation_extension (R := R) p hp'
  refine ⟨l,⟨hl,hb.trans ht⟩,?_⟩
  intro z hz
  exact targetChartGlued_valuation_extension_unique z l
    (hz.2.trans (hb.trans ht).symm) (hz.1.trans hl.symm)

/-- Every Scheme base change has unique valuative lifts, with both
pullback projections retained and no geometry premise on the new base. -/
theorem targetChartGlued_valuation_basechange {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := k)) {R K : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (q : Spec (CommRingCat.of R) ⟶ T)
    (p : Spec (CommRingCat.of K) ⟶ pullback (targetChartGluedBase (k := k) (n := n)) t)
    (hp : p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ q) :
    ∃! l : Spec (CommRingCat.of R) ⟶ pullback (targetChartGluedBase (k := k) (n := n)) t,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = p ∧
        l ≫ pullback.snd _ _ = q := by
  have h : (p ≫ pullback.fst _ _) ≫ targetChartGluedBase =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (q ≫ t) := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hp,Category.assoc]
  obtain ⟨l,⟨hl,hb⟩,hu⟩ := targetChartGlued_valuation_square (q ≫ t) (p ≫ pullback.fst _ _) h
  let z := pullback.lift l q hb
  have hz : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ z = p := by
    apply pullback.hom_ext
    · simpa only [z,Category.assoc,pullback.lift_fst] using hl
    · simpa only [z,Category.assoc,pullback.lift_snd] using hp.symm
  refine ⟨z,⟨hz,pullback.lift_snd _ _ _⟩,?_⟩
  intro w hw
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply hu
    constructor
    · rw [← Category.assoc,hw.1]
    · rw [Category.assoc,pullback.condition,← Category.assoc,hw.2]
  · exact hw.2.trans (pullback.lift_snd _ _ _).symm

end LocalDensityMass.RepresentationProjectiveCharts
