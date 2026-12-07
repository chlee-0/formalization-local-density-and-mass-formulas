import LocalDensityMass.LocalDensity.Odd.GramTransverseGlobalLawValue
import LocalDensityMass.LocalDensity.Odd.GramDensityNormalization

/-! The mass of the integral Gram tube and the density of the Gram-error law.

The integral Gram tube `T = {X ∈ M_n(A) : π^j ∣ (XᵀGX − G)_{ab}, a ≤ b}` is a union of
cosets of `π^j M_n(A)`. For a symmetric integral `G` the cosets are exactly the integral
lifts of the solutions of `XᵀGX = G` over `A/π^j`, and each coset has normalized Haar mass
`q^{-j n²}`. Hence `ν(T) · q^{j n²}` is the congruence count.

With the law `m = ν(T) q^{j·#Upper} • μV|_{π^j A^Upper}` this gives, for the
Gram of `L.h` in the scale-sorted Jordan basis and `j` above every scale, the
constant `2β`, where `β` is any half-normalized local density of `L.gram`. The proof uses
the exact count of `L.gram` at depth `j` (`densitySequence_eq_signedOrder`) and the
integral change of basis between the two Grams. -/

noncomputable section

open Set MeasureTheory Topology Filter
open scoped ENNReal Classical

namespace LocalDensity

section BasisChange

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem conj_preserves_gram {R : Type*} [CommRing R]
    (P Q B G X : Matrix (Fin n) (Fin n) R) (hPQ : P * Q = 1)
    (hG : P.transpose * B * P = G) (hX : X.transpose * G * X = G) :
    (P * X * Q).transpose * B * (P * X * Q) = B := by
  calc
    _ = Q.transpose * (X.transpose * (P.transpose * B * P) * X) * Q := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q.transpose * (P.transpose * B * P) * Q := by rw [hG, hX]
    _ = (P * Q).transpose * B * (P * Q) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B := by rw [hPQ]; simp

/-- Gram congruence counts are invariant under an integral change of basis. -/
theorem congruenceCount_eq_of_basisChange (π : A) (B G P Q : Matrix (Fin n) (Fin n) A)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hG : P.transpose * B * P = G) (k : ℕ) :
    congruenceCount π G k = congruenceCount π B k := by
  let f : A →+* LocalDensityMass.CongruenceRing π k := Ideal.Quotient.mk (Ideal.span {π ^ k})
  let P' := P.map f
  let Q' := Q.map f
  let B' := B.map f
  let G' := G.map f
  have hPQ' : P' * Q' = 1 := by
    simpa only [P', Q', Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)] using
      congrArg (fun X => X.map f) hPQ
  have hQP' : Q' * P' = 1 := by
    simpa only [P', Q', Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)] using
      congrArg (fun X => X.map f) hQP
  have hG' : P'.transpose * B' * P' = G' := by
    simpa only [P', B', G', Matrix.map_mul, Matrix.transpose_map] using
      congrArg (fun X => X.map f) hG
  have hB' : Q'.transpose * G' * Q' = B' := by
    calc
      _ = (P' * Q').transpose * B' * (P' * Q') := by
        rw [← hG']
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B' := by rw [hPQ']; simp
  exact Nat.card_congr
    { toFun := fun X => ⟨P' * X.val * Q', conj_preserves_gram P' Q' B' G' X.val hPQ' hG' X.property⟩
      invFun := fun Y => ⟨Q' * Y.val * P', conj_preserves_gram Q' P' G' B' Y.val hQP' hB' Y.property⟩
      left_inv := by
        intro X
        apply Subtype.ext
        change Q' * (P' * X.val * Q') * P' = X.val
        calc
          _ = (Q' * P') * X.val * (Q' * P') := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQP', Matrix.one_mul, Matrix.mul_one]
      right_inv := by
        intro Y
        apply Subtype.ext
        change P' * (Q' * Y.val * P') * Q' = Y.val
        calc
          _ = (P' * Q') * Y.val * (P' * Q') := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPQ', Matrix.one_mul, Matrix.mul_one] }

/-- The reduced Gram equation is the entrywise divisibility of the integral Gram error. -/
theorem reduced_gram_eq_iff (π : A) (j : ℕ) (G y : Matrix (Fin n) (Fin n) A) :
    (y.map (Ideal.Quotient.mk (Ideal.span {π ^ j}))).transpose *
        G.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) *
        y.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) =
      G.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) ↔
    ∀ a b, π ^ j ∣ (y.transpose * G * y - G) a b := by
  have h1 : (y.map (Ideal.Quotient.mk (Ideal.span {π ^ j}))).transpose *
        G.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) *
        y.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) =
      (y.transpose * G * y).map (Ideal.Quotient.mk (Ideal.span {π ^ j})) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rw [h1]
  constructor
  · intro h a b
    have h' := congrFun (congrFun h a) b
    rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h'
    rwa [Matrix.sub_apply]
  · intro h
    ext a b
    rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← Matrix.sub_apply]
    exact h a b

end BasisChange

end LocalDensity

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- The upper entries with the diagonal and the strict lower entries fill the square. -/
theorem card_upper_add_strictLower (n : ℕ) :
    Nat.card (Upper n) + n * (n - 1) / 2 = n * n := by
  have h1 : Nat.card (Upper n) + Nat.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} = n * n := by
    calc
      Nat.card (Upper n) + Nat.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} =
          Nat.card (Upper n ⊕ {p : Fin n × Fin n // ¬ p.1 ≤ p.2}) := Nat.card_sum.symm
      _ = Nat.card (Fin n × Fin n) :=
          Nat.card_congr (Equiv.sumCompl fun p : Fin n × Fin n => p.1 ≤ p.2)
      _ = n * n := by rw [Nat.card_prod, Nat.card_fin]
  have e : {p : Fin n × Fin n // ¬ p.1 ≤ p.2} ≃ (a : Fin n) × Fin a.val :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2.val,
        Fin.lt_def.1 (not_le.1 p.property)⟩⟩
      invFun := fun s => ⟨(s.1, ⟨s.2.val, s.2.isLt.trans s.1.isLt⟩),
        not_le.2 (Fin.lt_def.2 s.2.isLt)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : Nat.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} = n * (n - 1) / 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n]
    exact Finset.sum_range_id n
  rw [← h2]
  exact h1

section TubeMass

variable (A : Subring K)

/-- Integral matrices whose reduction modulo `π^j` is the prescribed matrix `c`. -/
def tubeFibre (π : A) (j : ℕ)
    (c : Matrix (Fin n) (Fin n) (LocalDensityMass.CongruenceRing π j)) : Set M :=
  {X | ∃ y : Matrix (Fin n) (Fin n) A, A.subtype.mapMatrix y = X ∧
    y.map (Ideal.Quotient.mk (Ideal.span {π ^ j})) = c}

theorem mapMatrix_subtype_injective :
    Function.Injective (fun y : Matrix (Fin n) (Fin n) A => A.subtype.mapMatrix y) := by
  intro y y' h
  ext a b
  exact congrFun (congrFun h a) b

/-- The zero fibre is the dilation by `π^j` of the integral matrices. -/
theorem tubeFibre_zero (π : A) (j : ℕ) :
    tubeFibre (n := n) A π j 0 =
      Set.range fun z : Matrix (Fin n) (Fin n) A => ((π : K) ^ j) • z.map Subtype.val := by
  ext X
  constructor
  · rintro ⟨y, rfl, hy⟩
    have hdvd (a b : Fin n) : ∃ w : A, y a b = π ^ j * w := by
      have h := congrFun (congrFun hy a) b
      rw [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at h
      exact h
    choose z hz using hdvd
    refine ⟨Matrix.of z, ?_⟩
    ext a b
    change (π : K) ^ j * ((z a b : A) : K) = ((y a b : A) : K)
    rw [hz a b, Subring.coe_mul, Subring.coe_pow]
  · rintro ⟨z, rfl⟩
    refine ⟨Matrix.of fun a b => π ^ j * z a b, ?_, ?_⟩
    · ext a b
      change ((π ^ j * z a b : A) : K) = (π : K) ^ j * ((z a b : A) : K)
      rw [Subring.coe_mul, Subring.coe_pow]
    · ext a b
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact dvd_mul_right _ _

/-- Every fibre is a translate of the zero fibre. -/
theorem tubeFibre_eq_preimage (π : A) (j : ℕ)
    (c : Matrix (Fin n) (Fin n) (LocalDensityMass.CongruenceRing π j)) :
    ∃ X₀ : M, tubeFibre A π j c = (fun X => X₀ + X) ⁻¹' tubeFibre A π j 0 := by
  have hlift (a b : Fin n) : ∃ x : A, Ideal.Quotient.mk (Ideal.span {π ^ j}) x = c a b :=
    Ideal.Quotient.mk_surjective (c a b)
  choose x hx using hlift
  let x₀ : Matrix (Fin n) (Fin n) A := Matrix.of x
  refine ⟨-(A.subtype.mapMatrix x₀), ?_⟩
  ext X
  constructor
  · rintro ⟨y, rfl, hy⟩
    refine ⟨-x₀ + y, by rw [map_add, map_neg], ?_⟩
    ext a b
    have hya := congrFun (congrFun hy a) b
    rw [Matrix.map_apply] at hya
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, map_add, map_neg]
    change -(Ideal.Quotient.mk (Ideal.span {π ^ j}) (x a b)) + _ = 0
    rw [hx a b, hya]
    exact neg_add_cancel _
  · rintro ⟨z, hz, hz0⟩
    refine ⟨x₀ + z, ?_, ?_⟩
    · rw [map_add, hz]
      exact add_neg_cancel_left _ _
    · ext a b
      have h0 := congrFun (congrFun hz0 a) b
      simp only [Matrix.map_apply, Matrix.zero_apply] at h0
      rw [Matrix.map_apply, Matrix.add_apply, map_add, h0, add_zero]
      exact hx a b

/-- Above the symmetric Gram, the upper divisibility of the tube controls every entry. -/
theorem dvd_gramError_of_upper (π : A) (j : ℕ) (G y : Matrix (Fin n) (Fin n) A)
    (hG : G.transpose = G)
    (h : ∀ p : Upper n, π ^ j ∣ (y.transpose * G * y - G) p.val.1 p.val.2) :
    ∀ a b, π ^ j ∣ (y.transpose * G * y - G) a b := by
  intro a b
  rcases le_total a b with hab | hba
  · exact h ⟨(a, b), hab⟩
  · have hs : (y.transpose * G * y - G).transpose = y.transpose * G * y - G := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hG, Matrix.mul_assoc]
    have hba' := h ⟨(b, a), hba⟩
    have heq : (y.transpose * G * y - G) a b = (y.transpose * G * y - G) b a := by
      calc (y.transpose * G * y - G) a b = (y.transpose * G * y - G).transpose b a := rfl
        _ = _ := by rw [hs]
    rw [heq]
    exact hba'

/-- **The mass of the integral Gram tube.** For normalized matrix Haar `ν` and a
symmetric integral Gram `G`, `ν(T) · q^{j n²}` is the number of solutions of `XᵀGX = G`
over `A/π^j`. -/
theorem integralTubeSet_measure_mul_card
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] [CompactSpace A]
    (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (π : A) (hπ : Irreducible π) (G : Matrix (Fin n) (Fin n) A) (hG : G.transpose = G)
    (j : ℕ) :
    ν (integralTubeSet A G π j) *
        ((LocalDensityMass.Hanke.DVR.q A ^ (j * (n * n)) : ℕ) : ℝ≥0∞) =
      (LocalDensity.congruenceCount π G j : ℝ≥0∞) := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  let R := LocalDensityMass.CongruenceRing π j
  have hcardR : Nat.card R = LocalDensityMass.Hanke.DVR.q A ^ j :=
    LocalDensityMass.Hanke.DVR.card_quot_pow π hπ j
  have hq : 0 < LocalDensityMass.Hanke.DVR.q A := Nat.card_pos (α := IsLocalRing.ResidueField A)
  haveI : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact pow_ne_zero _ hq.ne')
  haveI hMR : Finite (Matrix (Fin n) (Fin n) R) := inferInstanceAs (Finite (Fin n → Fin n → R))
  letI : Fintype (Matrix (Fin n) (Fin n) R) := Fintype.ofFinite _
  haveI : Finite (LocalDensity.CongruenceSolutions π G j) :=
    Finite.of_injective (fun X : LocalDensity.CongruenceSolutions π G j => X.val)
      Subtype.val_injective
  letI : Fintype (LocalDensity.CongruenceSolutions π G j) := Fintype.ofFinite _
  let F := tubeFibre (n := n) A π j
  have hF0c : IsClosed (F 0) := by
    change IsClosed (tubeFibre (n := n) A π j 0)
    rw [tubeFibre_zero]
    haveI : CompactSpace (Matrix (Fin n) (Fin n) A) :=
      inferInstanceAs (CompactSpace (Fin n → Fin n → A))
    exact (isCompact_range ((continuous_id.matrix_map continuous_subtype_val).const_smul
      ((π : K) ^ j))).isClosed
  have hmeas (c : Matrix (Fin n) (Fin n) R) : MeasurableSet (F c) := by
    obtain ⟨X₀, hX₀⟩ := tubeFibre_eq_preimage A π j c
    change MeasurableSet (tubeFibre A π j c)
    rw [hX₀]
    exact (hF0c.preimage (continuous_const.add continuous_id)).measurableSet
  have hmass (c : Matrix (Fin n) (Fin n) R) : ν (F c) = ν (F 0) := by
    obtain ⟨X₀, hX₀⟩ := tubeFibre_eq_preimage A π j c
    change ν (tubeFibre A π j c) = ν (tubeFibre A π j 0)
    rw [hX₀, measure_preimage_add]
  have hdisj (c d : Matrix (Fin n) (Fin n) R) (hcd : c ≠ d) : Disjoint (F c) (F d) := by
    refine Set.disjoint_left.2 ?_
    rintro X ⟨y, rfl, hy⟩ ⟨y', hyy, hy'⟩
    have hyy' : y' = y := mapMatrix_subtype_injective A hyy
    rw [hyy'] at hy'
    exact hcd (hy.symm.trans hy')
  -- the lattice is the union of all fibres
  have hP : (gramTubeTargetLattice n A : Set M) =
      ⋃ c ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin n) R)), F c := by
    ext X
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y.map (Ideal.Quotient.mk (Ideal.span {π ^ j})), y, rfl, rfl⟩
    · rintro ⟨c, y, rfl, -⟩
      exact ⟨y, trivial, rfl⟩
  -- the tube is the union of the fibres over the solutions
  have hT : integralTubeSet A G π j =
      ⋃ c ∈ (Finset.univ : Finset (LocalDensity.CongruenceSolutions π G j)), F c.val := by
    ext X
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨hint, hdiv⟩
      have hall := dvd_gramError_of_upper A π j G (integralPart A X) hG hdiv
      refine ⟨⟨(integralPart A X).map (Ideal.Quotient.mk (Ideal.span {π ^ j})),
        (LocalDensity.reduced_gram_eq_iff π j G (integralPart A X)).2 hall⟩,
        integralPart A X, mapMatrix_integralPart A hint, rfl⟩
    · rintro ⟨c, y, rfl, hy⟩
      refine ⟨fun a b => (y a b).property, fun p => ?_⟩
      rw [integralPart_mapMatrix]
      have hc := c.property
      rw [← hy] at hc
      exact (LocalDensity.reduced_gram_eq_iff π j G y).1 hc p.val.1 p.val.2
  have hsumP : ν (gramTubeTargetLattice n A : Set M) =
      (Fintype.card (Matrix (Fin n) (Fin n) R) : ℝ≥0∞) * ν (F 0) := by
    rw [hP, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun c _ => hmass c), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · exact fun c _ d _ hcd => hdisj c d hcd
    · exact fun c _ => hmeas c
  have hsumT : ν (integralTubeSet A G π j) =
      (Fintype.card (LocalDensity.CongruenceSolutions π G j) : ℝ≥0∞) * ν (F 0) := by
    rw [hT, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun c _ => hmass c.val), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    · exact fun c _ d _ hcd => hdisj c.val d.val (fun h => hcd (Subtype.ext h))
    · exact fun c _ => hmeas c.val
  have hcardM : Fintype.card (Matrix (Fin n) (Fin n) R) =
      LocalDensityMass.Hanke.DVR.q A ^ (j * (n * n)) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Fin n → Fin n → R) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, hcardR]
    ring
  have hcount : (Fintype.card (LocalDensity.CongruenceSolutions π G j) : ℝ≥0∞) =
      (LocalDensity.congruenceCount π G j : ℝ≥0∞) := by
    rw [LocalDensity.congruenceCount, Nat.card_eq_fintype_card]
  rw [hsumP, hcardM] at hν
  rw [hsumT, hcount, mul_assoc, mul_comm (ν (F 0)), hν, mul_one]

end TubeMass

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open LocalDensityMass GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Lower n → K
local notation "V" => Upper n → K

/-- **The Gram-error law on the lattice has density `2β`.** For the Gram
of `L.h` in the scale-sorted Jordan basis and `j` above every Jordan scale, the
pushforward of normalized matrix Haar restricted to the integral Gram tube under the
upper Gram error is `2β` times normalized coordinate Haar on `π^j · A^Upper`, for
any half-normalized local density `β` of the Gram `L.gram`. -/
theorem sortedGramTube_gramErrorLaw_density
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    [mW : MeasurableSpace W] [bW : @BorelSpace W _ mW]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (A : Subring K) [IsDiscreteValuationRing A] [Fintype (IsLocalRing.ResidueField A)]
    [CompactSpace A] [IsFractionRing A K] {L : BasedLattice A K n} {π : A}
    (J : JordanBasis L π)
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure W) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (j : ℕ) (hj : ∀ i, J.scale i < j)
    (β : ℝ) (hβ : LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) β) :
    let G := LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h
    Measure.map (upperGramError (A.subtype.mapMatrix G)) (ν.restrict (integralTubeSet A G π j)) =
      ENNReal.ofReal (2 * β) •
        μV.restrict (Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)) := by
  intro G
  let b' := J.basis.reindex (Tuple.sort J.scale).symm
  have hv : Measure.map (upperGramError (A.subtype.mapMatrix G))
      (ν.restrict (integralTubeSet A G π j)) =
      (ν (integralTubeSet A G π j) *
          ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)) •
        μV.restrict (Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)) :=
    sortedGramTube_gramErrorLaw_value (mM := mM) (bM := bM) (mW := mW) (bW := bW)
      (mV := mV) (bV := bV) A J hA hball μL μV ν hL hV hν I hπirred hπ hna hπnorm hTwo
      hTwoNorm j hj
  rw [hv]
  congr 1
  -- symmetry of the sorted Gram
  have hGd : G = Matrix.diagonal (fun i => π ^ J.scale (Tuple.sort J.scale i) *
      (J.unit (Tuple.sort J.scale i) : A)) := J.gram_in_sorted_scale_basis
  have hGs : G.transpose = G := by rw [hGd]; exact Matrix.diagonal_transpose _
  -- the tube mass
  have hmass := integralTubeSet_measure_mul_card A ν hν π hπirred G hGs j
  -- Change of basis from the Gram
  let P := (Pi.basisFun A (Fin n)).toMatrix b'
  let Q := b'.toMatrix (Pi.basisFun A (Fin n))
  have hPQ : P * Q = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (b := Pi.basisFun A (Fin n)) (b' := b')
  have hQP : Q * P = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (b := b') (b' := Pi.basisFun A (Fin n))
  have hPG : P.transpose * L.gram * P = G := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := Pi.basisFun A (Fin n))
      (c := b') (B := L.h)
    have h1 : LinearMap.BilinForm.toMatrix' L.h = L.gram :=
      LinearMap.BilinForm.toMatrix'_toBilin' L.gram
    rw [LinearMap.BilinForm.toMatrix_basisFun, h1] at h
    exact h
  have hcount : LocalDensity.congruenceCount π G j = LocalDensity.congruenceCount π L.gram j :=
    LocalDensity.congruenceCount_eq_of_basisChange π L.gram G P Q hPQ hQP hPG j
  -- The density term at depth j
  have hj1 : 1 ≤ j := by
    have := hj ⟨0, L.rank_pos⟩
    omega
  have hscale : ∀ i : J.ScaleIndex, i.val ≤ j - 1 := by
    intro i
    have hi : i.val ∈ Finset.univ.image J.scale := i.property
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hi
    have := hj t
    omega
  have hc := J.hasLocalDensity_eq_signedOrder hπirred hTwo hscale
  have hdsj := J.densitySequence_eq_signedOrder hπirred hTwo (m := j - 1) (b := j - 1)
    (Nat.lt_succ_self _) hscale
  have hβc := hβ.unique hc
  have hds : LocalDensity.densitySequence π L.gram (IsLocalRing.ResidueField A) j = β := by
    have hjj : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [← hjj, hdsj, hβc]
  set qn := LocalDensityMass.Hanke.DVR.q A with hqn
  have hcardκ : Fintype.card (IsLocalRing.ResidueField A) = qn := Nat.card_eq_fintype_card.symm
  have hq0 : 0 < qn := Nat.card_pos (α := IsLocalRing.ResidueField A)
  have hqR : (qn : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h2β : 2 * β = (qn : ℝ) ^ (-((j * (n * (n - 1) / 2) : ℕ) : ℤ)) *
      (LocalDensity.congruenceCount π L.gram j : ℝ) := by
    rw [← hds, LocalDensity.densitySequence, LocalDensity.unhalvedDensitySequence, hcardκ]
    ring
  have hUd : Fintype.card (Upper n) + n * (n - 1) / 2 = n * n := by
    rw [← Nat.card_eq_fintype_card]
    exact card_upper_add_strictLower n
  let D : ℝ≥0∞ := ((qn ^ (j * (n * (n - 1) / 2)) : ℕ) : ℝ≥0∞)
  have hD0 : D ≠ 0 := by
    change ((qn ^ (j * (n * (n - 1) / 2)) : ℕ) : ℝ≥0∞) ≠ 0
    exact_mod_cast pow_ne_zero _ hq0.ne'
  have hDt : D ≠ ⊤ := ENNReal.natCast_ne_top _
  have hLeft : ν (integralTubeSet A G π j) *
      ((qn ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) * D =
      (LocalDensity.congruenceCount π L.gram j : ℝ≥0∞) := by
    change ν (integralTubeSet A G π j) * ((qn ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) *
      ((qn ^ (j * (n * (n - 1) / 2)) : ℕ) : ℝ≥0∞) = _
    rw [mul_assoc, ← Nat.cast_mul, ← pow_add, ← mul_add, hUd, hmass, hcount]
  have hRight : ENNReal.ofReal (2 * β) * D =
      (LocalDensity.congruenceCount π L.gram j : ℝ≥0∞) := by
    have hreal : (qn : ℝ) ^ (-((j * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        (LocalDensity.congruenceCount π L.gram j : ℝ) *
          ((qn ^ (j * (n * (n - 1) / 2)) : ℕ) : ℝ) =
        (LocalDensity.congruenceCount π L.gram j : ℝ) := by
      rw [zpow_neg, zpow_natCast, Nat.cast_pow]
      have hx : (qn : ℝ) ^ (j * (n * (n - 1) / 2)) ≠ 0 := pow_ne_zero _ hqR
      calc ((qn : ℝ) ^ (j * (n * (n - 1) / 2)))⁻¹ *
            (LocalDensity.congruenceCount π L.gram j : ℝ) * (qn : ℝ) ^ (j * (n * (n - 1) / 2)) =
          (LocalDensity.congruenceCount π L.gram j : ℝ) *
            (((qn : ℝ) ^ (j * (n * (n - 1) / 2)))⁻¹ * (qn : ℝ) ^ (j * (n * (n - 1) / 2))) := by
            ring
        _ = _ := by rw [inv_mul_cancel₀ hx, mul_one]
    have hnonneg : 0 ≤ (qn : ℝ) ^ (-((j * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        (LocalDensity.congruenceCount π L.gram j : ℝ) :=
      mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    change ENNReal.ofReal (2 * β) * ((qn ^ (j * (n * (n - 1) / 2)) : ℕ) : ℝ≥0∞) = _
    rw [h2β, ← ENNReal.ofReal_natCast ((qn ^ (j * (n * (n - 1) / 2)) : ℕ)),
      ← ENNReal.ofReal_mul hnonneg, hreal, ENNReal.ofReal_natCast]
  calc ν (integralTubeSet A G π j) * ((qn ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) =
        ν (integralTubeSet A G π j) * ((qn ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) *
          (D * D⁻¹) := by rw [ENNReal.mul_inv_cancel hD0 hDt, mul_one]
    _ = (ν (integralTubeSet A G π j) * ((qn ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) * D) *
          D⁻¹ := (mul_assoc _ _ _).symm
    _ = (ENNReal.ofReal (2 * β) * D) * D⁻¹ := by rw [hLeft, hRight]
    _ = ENNReal.ofReal (2 * β) := by rw [mul_assoc, ENNReal.mul_inv_cancel hD0 hDt, mul_one]

end LocalDensity.Odd.JordanBasis
