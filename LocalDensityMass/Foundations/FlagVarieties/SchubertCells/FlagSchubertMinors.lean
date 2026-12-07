import LocalDensityMass.Foundations.FlagVarieties.Families.FlagAffineSlice
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphPivotCover
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Determinantal receivers in the graph charts.
These local rank loci do not construct a global Schubert filtration or fixed point. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite TensorProduct
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N : Type}
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Literal minors, with all row and column choices, including repeated choices. -/
def ideal (A : Matrix M N R) (p : ℕ) : Ideal R :=
  Ideal.span (Set.range (fun rc : (Fin p → M) × (Fin p → N) =>
    (A.submatrix rc.1 rc.2).det))

/-- The whole minor ideal is killed exactly when all literal evaluated minors vanish. -/
theorem ideal_le_ker_iff {S : Type u} [CommRing S] (φ : R →+* S)
    (A : Matrix M N R) (p : ℕ) :
    ideal A p ≤ RingHom.ker φ ↔
      ∀ (r : Fin p → M) (c : Fin p → N), ((A.map φ).submatrix r c).det = 0 := by
  rw [ideal,Ideal.span_le]
  constructor
  · intro h r c
    have hz := h (Set.mem_range_self (r,c))
    change φ (A.submatrix r c).det = 0 at hz
    exact (RingHom.map_det φ _).symm.trans hz
  · intro h z hz
    obtain ⟨⟨r,c⟩,rfl⟩ := hz
    change φ (A.submatrix r c).det = 0
    exact (RingHom.map_det φ _).trans (h r c)

/-- Vanishing of all p-minors kills every p-dimensional matrix sandwich. -/
theorem sandwich_det_zero (A : Matrix M N R) (p : ℕ)
    (h : ∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0)
    (P : Matrix (Fin p) M R) (Q : Matrix N (Fin p) R) : (P * (A * Q)).det = 0 := by
  rw [SubspaceGraphChart.det_rectangular_expansion]
  apply Finset.sum_eq_zero
  intro r _
  have he : (A * Q).submatrix r id = (A.submatrix r id) * Q := by
    simpa only [Matrix.submatrix_id_id] using Matrix.submatrix_mul A Q r id id Function.bijective_id
  rw [he,← Matrix.det_transpose,Matrix.transpose_mul,SubspaceGraphChart.det_rectangular_expansion]
  have hz : ∑ c : Fin p → N, (∏ i, Q.transpose i (c i)) *
      (((A.submatrix r id).transpose).submatrix c id).det = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hm : ((A.submatrix r id).transpose).submatrix c id = (A.submatrix r c).transpose := rfl
    rw [hm,Matrix.det_transpose,h r c,mul_zero]
  rw [hz,mul_zero]

variable {K : Type u} [Field K]

/-- Exact field rank detection, including zero-sized minors and empty matrix blocks. -/
theorem minors_zero_iff (A : Matrix M N K) (p : ℕ) :
    (∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0) ↔ A.rank < p := by
  constructor
  · intro h
    by_contra hn
    have hp : finrank K (Fin p → K) ≤ finrank K (LinearMap.range A.mulVecLin) := by
      simpa only [Module.finrank_pi,Fintype.card_fin,Module.finrank_self,mul_one] using (show p ≤ finrank K (LinearMap.range A.mulVecLin) from Nat.le_of_not_gt hn)
    obtain ⟨v,hv⟩ := finrank_le_iff_exists_linearMap.mp hp
    let w := (LinearMap.range A.mulVecLin).subtype.comp v
    have hw : Function.Injective w := Subtype.val_injective.comp hv
    obtain ⟨l,hl⟩ := w.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hw)
    obtain ⟨s,hs⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (fun x => by
        obtain ⟨y,hy⟩ := x.property
        exact ⟨y,Subtype.ext hy⟩))
    let q := s.comp v
    have he : l.comp (A.mulVecLin.comp q) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      have hsx := congrArg Subtype.val (congrArg (fun f => f (v x)) hs)
      have hlx := congrArg (fun f => f x) hl
      change l (A.mulVecLin (s (v x))) = x
      change A.mulVecLin (s (v x)) = (v x).val at hsx
      rw [hsx]
      exact hlx
    have hm : (LinearMap.toMatrix' l) * (A * LinearMap.toMatrix' q) = 1 := by
      have ht := congrArg LinearMap.toMatrix' he
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin'] using ht
    have hz := sandwich_det_zero A p h (LinearMap.toMatrix' l) (LinearMap.toMatrix' q)
    rw [hm,Matrix.det_one] at hz
    exact one_ne_zero hz
  · intro h r c
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    have hl := Matrix.rank_submatrix_le A r c
    rw [hr,Fintype.card_fin] at hl
    omega
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)

/-- The exact rank-nullity equation for the base-field graph intersection. -/
theorem incidence_rank_add_intersection (A : Matrix J I k) :
    (incidenceMatrix b c A 0).rank +
      finrank k ↥(scalarGraph b k A ⊓ scalarGraph c k 0) = Fintype.card I := by
  let e := scalarEmbedding b k A
  let f := (scalarQuotient c k 0).comp e
  have hi : Function.Injective e := by
    apply Function.LeftInverse.injective (g := scalarRetraction b k)
    intro x
    exact congrArg (fun t => t x) (scalarEmbedding_retraction b k A)
  have hm : (incidenceMatrix b c A 0).mulVecLin = f := by
    apply (Pi.basisFun k I).ext
    intro i
    funext j
    simpa only [f,e,LinearMap.comp_apply,Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply]
      using incidenceMatrix_coefficient b c A 0 j i
  have hk : (LinearMap.ker f).map e = scalarGraph b k A ⊓ scalarGraph c k 0 := by
    rw [LinearMap.ker_comp,scalarQuotient_ker,Submodule.map_comap_eq,scalarEmbedding_range]
  have hd := (Submodule.equivMapOfInjective e hi (LinearMap.ker f)).finrank_eq
  rw [hk] at hd
  change finrank k (LinearMap.range (incidenceMatrix b c A 0).mulVecLin) + _ = _
  rw [hm,← hd]
  simpa only [Module.finrank_pi,Fintype.card_fin,Module.finrank_self,mul_one] using f.finrank_range_add_finrank_ker

/-- The whole determinantal ideal in the polynomial chart algebra. -/
def schubertMinorIdeal (p : ℕ) : Ideal (MvPolynomial (J × I) k) :=
  DeterminantalRank.ideal (incidenceMatrix b c (universal (k := k) (I := I) (J := J)) 0) p

/-- A quotient Scheme; its defining ideal is not radicalized. -/
abbrev schubertMinorObject (p : ℕ) :=
  AffineEtaleReduction.affine (A := k) (MvPolynomial (J × I) k ⧸ schubertMinorIdeal b c p)

def schubertMinorInclusion (p : ℕ) : schubertMinorObject b c p ⟶ object k I J :=
  AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ k (schubertMinorIdeal b c p))

theorem schubertMinorInclusion_closed (p : ℕ) : IsClosedImmersion (schubertMinorInclusion b c p).left :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)

/-- Exact all-Scheme lift criterion, including nonreduced and empty tests. -/
theorem schubertMinor_lift_iff (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ object k I J) :
    (∃! z : X ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = q) ↔
      ∀ (r : Fin p → J') (t : Fin p → I),
        ((incidenceMatrix b c (coordinates q) 0).submatrix r t).det = 0 := by
  let R := MvPolynomial (J × I) k
  let φ := NaiveOrthogonal.affineOverHomEquiv R X q
  have he : (incidenceMatrix b c (universal (k := k) (I := I) (J := J)) 0).map φ =
      incidenceMatrix b c (coordinates q) 0 := by
    rw [incidenceMatrix_map]
    have hz : (0 : Matrix J' I' R).map φ = 0 := by ext j i; exact map_zero φ
    rw [hz]
    rfl
  rw [← he]
  have hiff := DeterminantalRank.ideal_le_ker_iff φ.toRingHom
    (incidenceMatrix b c (universal (k := k) (I := I) (J := J)) 0) p
  apply Iff.trans ?_ hiff
  change (∃! z : X ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = q) ↔
    schubertMinorIdeal b c p ≤ RingHom.ker φ.toRingHom
  letI := schubertMinorInclusion_closed b c p
  letI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  constructor
  · rintro ⟨z,hz,_⟩ a ha
    have hc := congrArg (NaiveOrthogonal.affineOverHomEquiv R X) hz
    rw [schubertMinorInclusion,SmoothSchemeCenterFactorization.coordinates_postcompose] at hc
    change ((NaiveOrthogonal.affineOverHomEquiv (R ⧸ schubertMinorIdeal b c p) X) z).comp
      (Ideal.Quotient.mkₐ k (schubertMinorIdeal b c p)) = φ at hc
    change φ a = 0
    rw [← hc,AlgHom.comp_apply,show Ideal.Quotient.mkₐ k (schubertMinorIdeal b c p) a = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  · intro h
    let ψ := Ideal.Quotient.liftₐ (schubertMinorIdeal b c p) φ (fun a ha => h ha)
    let z := (NaiveOrthogonal.affineOverHomEquiv (R ⧸ schubertMinorIdeal b c p) X).symm ψ
    have hz : z ≫ schubertMinorInclusion b c p = q := by
      apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
      rw [schubertMinorInclusion,SmoothSchemeCenterFactorization.coordinates_postcompose,Equiv.apply_symm_apply]
      rfl
    exact ⟨z,hz,fun y hy => (cancel_mono (schubertMinorInclusion b c p)).mp (hy.trans hz.symm)⟩
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)

/-- The tensor-unit comparison retains the vector carrier. -/
theorem incidence_rank_add_rational_intersection (A : Matrix J I k) :
    (incidenceMatrix b c A 0).rank +
      finrank k ↥(rationalGraphSubspace b A ⊓ rationalGraphSubspace c 0) = Fintype.card I := by
  have hd : finrank k ↥(rationalGraphSubspace b A ⊓ rationalGraphSubspace c 0) =
      finrank k ↥(scalarGraph b k A ⊓ scalarGraph c k 0) := by
    rw [rationalGraphSubspace,rationalGraphSubspace,← Submodule.map_inf _ (TensorProduct.lid k V).injective]
    exact (TensorProduct.lid k V).finrank_map_eq _
  rw [hd]
  exact incidence_rank_add_intersection b c A

/-- Exact field endpoint in the same carrier and section-ring normalization.
The strict additive form also handles p=0 and all empty coordinate blocks. -/
theorem schubertMinor_field_lift_iff (p : ℕ)
    (q : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J) :
    (∃! z : NaiveOrthogonal.affineTest (A := k) k ⟶ schubertMinorObject b c p,
      z ≫ schubertMinorInclusion b c p = q) ↔
    Fintype.card I < finrank k
      ↥(rationalGraphSubspace b ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)) ⊓
        rationalGraphSubspace c 0) + p := by
  rw [schubertMinor_lift_iff]
  let φ := (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom
  let A := (coordinates q).map φ
  have he : (incidenceMatrix b c (coordinates q) 0).map φ = incidenceMatrix b c A 0 := by
    rw [incidenceMatrix_map]
    have hz : (0 : Matrix J' I' (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) k))).map φ = 0 := by
      ext j i; exact map_zero φ
    rw [hz]
  have hh : (∀ (r : Fin p → J') (t : Fin p → I),
      ((incidenceMatrix b c (coordinates q) 0).submatrix r t).det = 0) ↔
      ∀ (r : Fin p → J') (t : Fin p → I), ((incidenceMatrix b c A 0).submatrix r t).det = 0 := by
    constructor
    · intro h r t
      have hm := φ.toRingHom.map_det ((incidenceMatrix b c (coordinates q) 0).submatrix r t)
      change φ _ = (((incidenceMatrix b c (coordinates q) 0).map φ).submatrix r t).det at hm
      rw [he, h r t,map_zero] at hm
      exact hm.symm
    · intro h r t
      apply (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective
      have hm := φ.toRingHom.map_det ((incidenceMatrix b c (coordinates q) 0).submatrix r t)
      change φ _ = (((incidenceMatrix b c (coordinates q) 0).map φ).submatrix r t).det at hm
      rw [he,h r t] at hm
      exact hm.trans (map_zero φ).symm
  rw [hh,DeterminantalRank.minors_zero_iff]
  have hd := incidence_rank_add_rational_intersection b c A
  change (incidenceMatrix b c A 0).rank < p ↔ Fintype.card I <
    finrank k ↥(rationalGraphSubspace b A ⊓ rationalGraphSubspace c 0) + p
  omega
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The fixed zero graph normalizes to the subspace. -/
theorem rationalGraphSubspace_adapted_zero (U : Submodule k V) :
    rationalGraphSubspace (adaptedBasis U) 0 = U := by
  rw [rationalGraphSubspace,adaptedBasis_scalarGraph_zero]
  apply le_antisymm
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simpa using U.zero_mem
    | add x y hx hy => simpa only [map_add] using U.add_mem hx hy
    | tmul a v =>
      simpa only [AlgebraTensorModule.lTensor_tmul,Submodule.coe_subtype,LinearEquiv.coe_coe,TensorProduct.lid_tmul] using
        U.smul_mem a v.property
  · intro x hx
    refine ⟨_,⟨(1 : k) ⊗ₜ[k] (⟨x,hx⟩ : U),rfl⟩,?_⟩
    simp only [AlgebraTensorModule.lTensor_tmul,Submodule.coe_subtype,LinearEquiv.coe_coe,TensorProduct.lid_tmul,one_smul]
end LocalDensityMass.SubspaceGraphChart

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
open SubspaceGraphChart
variable (W U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Whole minor receiver in the stage's graph chart. -/
abbrev quotientFieldGraphSchubertMinorObject (p : ℕ) :=
  schubertMinorObject (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U) p

def quotientFieldGraphSchubertMinorInclusion (p : ℕ) :
    L.quotientFieldGraphSchubertMinorObject D m hm K W U p ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U) p

theorem quotientFieldGraphSchubertMinorInclusion_closed (p : ℕ) :
    IsClosedImmersion (L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p).left :=
  schubertMinorInclusion_closed _ _ _

/-- Chart, fixed U and field normalization: no supplied rank condition. -/
theorem quotientFieldGraphSchubertMinor_field_iff (p : ℕ)
    (q : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldGraphSchubertMinorObject D m hm K W U p,
      z ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p = q) ↔
    finrank K W < finrank K ↥(rationalGraphSubspace
      (L.quotientFieldSubspaceGraphBasis D m hm K W)
      ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) K)) ⊓ U) + p := by
  have he := schubertMinor_field_lift_iff (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U) p q
  have hU : rationalGraphSubspace (L.quotientFieldSubspaceGraphBasis D m hm K U) 0 = U :=
    rationalGraphSubspace_adapted_zero U
  rw [hU] at he
  simpa only [quotientFieldGraphSchubertMinorInclusion,Fintype.card_fin] using he
/-- Whole all-Scheme equations for this same receiver, without a reduced test premise. -/
theorem quotientFieldGraphSchubertMinor_lift_iff (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : X ⟶ L.quotientFieldGraphSchubertMinorObject D m hm K W U p,
      z ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p = q) ↔
    ∀ (r : Fin p → Fin (finrank K (complement U))) (t : Fin p → Fin (finrank K W)),
      ((incidenceMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W)
        (L.quotientFieldSubspaceGraphBasis D m hm K U) (coordinates q) 0).submatrix r t).det = 0 :=
  schubertMinor_lift_iff _ _ _ _ _

/-- The usual Schubert inequality for every allowable intersection rank d. -/
theorem quotientFieldGraphSchubertMinor_intersection_iff
    (d : ℕ) (hd : d ≤ finrank K W)
    (q : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : NaiveOrthogonal.affineTest (A := K) K ⟶
      L.quotientFieldGraphSchubertMinorObject D m hm K W U (finrank K W - d + 1),
      z ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W U (finrank K W - d + 1) = q) ↔
    d ≤ finrank K ↥(rationalGraphSubspace (L.quotientFieldSubspaceGraphBasis D m hm K W)
      ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := K) K)) ⊓ U) := by
  rw [L.quotientFieldGraphSchubertMinor_field_iff]
  omega
end LocalDensityMass.BasedLattice
