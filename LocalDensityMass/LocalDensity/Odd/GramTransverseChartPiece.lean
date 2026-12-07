import LocalDensityMass.LocalDensity.Odd.GramTransverseTubeErrorSet
import LocalDensityMass.LocalDensity.Odd.GramTransverseUniformChain

/-! The chart piece as a product set (the cover by charts, step 3).

Let `φ` be the uniform group chart at the identity and, for an integral transverse point
`z`, let `f (x, w) = φ x · (1 + scaledUpper (ψ w))` be the product chart with linear part
`D`. For small `r` the chart piece `P_r = D '' closedBall (D⁻¹ (f a)) r` is exactly the set
of tube matrices whose isometry factor lies in `U_r = {g | ∃ x ∈ closedBall 0 r, g = φ x}`
and whose upper Gram error lies in `C_r = π^j · closedBall (E z) r`. The set `U_r`
depends only on `φ` and `r`, not on `z`. It is measurable, since it is also the set of
`g` with `g · T(E z) ∈ P_r`. If the Gram-error law of `P_r` is `c • μV.restrict C_r`, then
`ν (T ∩ gramError⁻¹ C ∩ Ψ⁻¹ U_r) = c · μV C` for each measurable `C ⊆ C_r`. -/

noncomputable section

open Set Metric MeasureTheory Topology Filter
open scoped ENNReal Classical Pointwise Matrix.Norms.Elementwise

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

section Algebra

variable (A : Subring K)

theorem mapMatrix_injective :
    Function.Injective (A.subtype.mapMatrix : Matrix (Fin n) (Fin n) A → M) :=
  fun X Y h => Matrix.ext fun a b => Subtype.ext (congr_fun (congr_fun h a) b)

theorem mapMatrix_scaledUpper (π : A) (s : Fin n → ℕ) (j : ℕ) (y : Upper n → A) :
    A.subtype.mapMatrix (scaledUpper π s j y) =
      scaledUpper (π : K) s j (fun t => (y t : K)) := by
  refine Matrix.ext fun a b => ?_
  change ((π ^ (j - s a) * upperEntry y a b : A) : K) =
    (π : K) ^ (j - s a) * upperEntry (fun t => (y t : K)) a b
  unfold upperEntry
  split_ifs <;> simp

theorem upperGramError_mapMatrix (G Y : Matrix (Fin n) (Fin n) A) :
    upperGramError (A.subtype.mapMatrix G) (A.subtype.mapMatrix Y) =
      fun t => (((Y.transpose * G * Y - G) t.val.1 t.val.2 : A) : K) := by
  have htr : (A.subtype.mapMatrix Y).transpose = A.subtype.mapMatrix Y.transpose :=
    Matrix.ext fun _ _ => rfl
  funext t
  change ((A.subtype.mapMatrix Y).transpose * A.subtype.mapMatrix G * A.subtype.mapMatrix Y -
    A.subtype.mapMatrix G) t.val.1 t.val.2 = _
  rw [htr, ← map_mul, ← map_mul, ← map_sub]
  rfl

theorem isUnit_of_transpose_mul_mul_eq {G Y : Matrix (Fin n) (Fin n) A} (hdet : G.det ≠ 0)
    (h : Y.transpose * G * Y = G) : IsUnit Y := by
  apply (Matrix.isUnit_iff_isUnit_det Y).mpr
  have hh := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_transpose] at hh
  have hsq : Y.det * Y.det = 1 := by
    apply mul_left_cancel₀ hdet
    calc G.det * (Y.det * Y.det) = Y.det * G.det * Y.det := by ring
      _ = G.det := hh
      _ = G.det * 1 := (mul_one _).symm
  exact ⟨⟨Y.det, Y.det, hsq, hsq⟩, rfl⟩

/-- Points of a closed ball of radius at most one around an integral vector are integral. -/
theorem exists_integral_of_mem_closedBall (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (w : Upper n → A) {r : ℝ} (hr : r ≤ 1) {y : V}
    (hy : y ∈ closedBall (fun t => (w t : K)) r) : ∃ t : Upper n → A, (fun q => (t q : K)) = y := by
  have hq : ∀ q, y q ∈ A := by
    intro q
    have h1 : ‖y q - (w q : K)‖ ≤ 1 := by
      have h2 : ‖(y - fun t => (w t : K)) q‖ ≤ ‖y - fun t => (w t : K)‖ := norm_le_pi_norm _ q
      rw [mem_closedBall, dist_eq_norm] at hy
      exact h2.trans (hy.trans hr)
    have h3 : y q - (w q : K) ∈ A := (hball _).2 h1
    have h4 := A.add_mem h3 (w q).property
    simpa using h4
  exact ⟨fun q => ⟨y q, hq q⟩, rfl⟩

theorem continuous_mapMatrix_isometry (G : Matrix (Fin n) (Fin n) A) :
    Continuous fun g : matrixIsometryGroup G =>
      A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) := by
  have h : Continuous fun g : matrixIsometryGroup G =>
      ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) :=
    Units.continuous_val.comp continuous_subtype_val
  exact continuous_pi fun a => continuous_pi fun b =>
    continuous_subtype_val.comp ((continuous_apply b).comp ((continuous_apply a).comp h))

/-- The group piece `{g | g · C₀ ∈ D '' closedBall c r}` is measurable. -/
theorem measurableSet_groupPiece [ProperSpace K] (G : Matrix (Fin n) (Fin n) A)
    [MeasurableSpace (matrixIsometryGroup G)] [BorelSpace (matrixIsometryGroup G)]
    (D : (L × V) ≃L[K] M) (c : L × V) (r : ℝ) (C₀ : M) :
    MeasurableSet {g : matrixIsometryGroup G |
      A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * C₀ ∈
        D '' closedBall c r} := by
  have hcl : IsClosed (D '' closedBall c r) :=
    ((isCompact_closedBall c r).image D.continuous).isClosed
  exact (hcl.preimage ((continuous_mapMatrix_isometry A G).matrix_mul continuous_const)).measurableSet

end Algebra

section Chart

variable (A : Subring K) [IsDiscreteValuationRing A] [CompactSpace A]
  (I : Ideal A) [IsAdicComplete I A] (π : A) (hπI : π ∈ I) (hπ : π ≠ 0)
  (hπm : π ∈ IsLocalRing.maximalIdeal A) (s : Fin n → ℕ) (u : Fin n → Aˣ) (j : ℕ)
  (hTwo : IsUnit (2 : A)) (hs : ∀ t, s t < j)

theorem gramTubeTransversal_val (y : Upper n → A) :
    (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val =
      1 + scaledUpper π s j ((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm y) :=
  IsUnit.unit_spec _

theorem mapMatrix_gramTubeTransversal (y : Upper n → A) :
    A.subtype.mapMatrix (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val =
      1 + scaledUpper (π : K) s j
        (fun t => (((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm y t : A) : K)) := by
  rw [gramTubeTransversal_val A I π hπI hπm s u j hTwo hs, map_add, map_one,
    mapMatrix_scaledUpper]

/-- **Product readout.** The matrix `g · T(y)` lies in the tube, its isometry factor is `g`,
and its literal upper Gram error is `π^j · y`. -/
theorem isometryFactor_product_readout
    (g : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
    (y : Upper n → A) :
    A.subtype.mapMatrix (((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
        (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val) ∈
        integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j ∧
      isometryFactor A I π hπI hπ hπm s u j hTwo hs
        (A.subtype.mapMatrix (((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
          (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val)) = g ∧
      upperGramError (A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
        (A.subtype.mapMatrix (((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
          (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val)) =
        fun t => (π : K) ^ j * (y t : K) := by
  let Gd := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let P := gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs
  let Gm : Matrix (Fin n) (Fin n) A := ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A)
  let Tm := (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val
  have hGm : Gm.transpose * Gd * Gm = Gd := g.property
  let p := (isometryGroupEquiv A Gd g, y)
  have hPp : (P p).val = Gm * Tm :=
    gramTubeProductHomeomorph_apply_val A I π hπI hπ hπm s u j hTwo hs p
  have hpart : integralPart A (A.subtype.mapMatrix (Gm * Tm)) = Gm * Tm :=
    integralPart_mapMatrix A _
  have hX : A.subtype.mapMatrix (Gm * Tm) ∈ integralTubeSet A Gd π j := by
    refine ⟨fun a b => ((Gm * Tm) a b).property, ?_⟩
    rw [hpart, ← hPp]
    exact fun q => (P p).property q
  refine ⟨hX, ?_, ?_⟩
  · have hsymm : P.symm ⟨integralPart A (A.subtype.mapMatrix (Gm * Tm)), hX.2⟩ = p := by
      apply P.injective
      refine (P.apply_symm_apply _).trans ?_
      apply Subtype.ext
      change integralPart A (A.subtype.mapMatrix (Gm * Tm)) = (P p).val
      rw [hPp, hpart]
    unfold isometryFactor
    rw [dif_pos hX]
    change (isometryGroupEquiv A Gd).symm
      (P.symm ⟨integralPart A (A.subtype.mapMatrix (Gm * Tm)), hX.2⟩).1 = g
    rw [hsymm]
    exact (isometryGroupEquiv A Gd).symm_apply_apply g
  · change upperGramError (A.subtype.mapMatrix Gd) (A.subtype.mapMatrix (Gm * Tm)) = _
    rw [map_mul, upperGramError_isometry_mul A Gd Gm hGm, upperGramError_mapMatrix]
    funext t
    have h := integralCoordinatesEquiv_gram_error_entry I π s u j hπI hTwo hs y t
    dsimp only at h
    change (((Tm.transpose * Gd * Tm - Gd) t.val.1 t.val.2 : A) : K) = _
    rw [show Tm = 1 + scaledUpper π s j ((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm y)
      from gramTubeTransversal_val A I π hπI hπm s u j hTwo hs y, h]
    simp

/-- **Tube decomposition.** Every tube matrix is `Ψ(X) · T(y)` for some integral `y`. -/
theorem exists_eq_isometryFactor_mul_transversal {X : M}
    (hX : X ∈ integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j) :
    ∃ y : Upper n → A, X = A.subtype.mapMatrix
      ((((isometryFactor A I π hπI hπ hπm s u j hTwo hs X :
          matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) :
          (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
        (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val) := by
  let Gd := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let P := gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs
  let q := P.symm ⟨integralPart A X, hX.2⟩
  refine ⟨q.2, ?_⟩
  have hΨ : isometryFactor A I π hπI hπ hπm s u j hTwo hs X =
      (isometryGroupEquiv A Gd).symm q.1 := by
    unfold isometryFactor
    rw [dif_pos hX]
  have hval : ((((isometryGroupEquiv A Gd).symm q.1 : matrixIsometryGroup Gd) :
      (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) = q.1.val :=
    IsUnit.unit_spec q.1.property.1
  have hq : q.1.val * (gramTubeTransversal I π hπI hπm s u j hTwo hs q.2).val =
      integralPart A X := by
    rw [← gramTubeProductHomeomorph_apply_val A I π hπI hπ hπm s u j hTwo hs q]
    change (P (P.symm ⟨integralPart A X, hX.2⟩)).val = integralPart A X
    exact congrArg Subtype.val (P.apply_symm_apply _)
  rw [hΨ, hval, hq, mapMatrix_integralPart A hX.1]

/-- Two product presentations with the same matrix have the same isometry factor. -/
theorem isometry_eq_of_product_eq (hπ0 : π ≠ 0)
    (g g' : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
    (y y' : Upper n → A)
    (h : A.subtype.mapMatrix (((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
        (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val) =
      A.subtype.mapMatrix (((g' : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
        (gramTubeTransversal I π hπI hπm s u j hTwo hs y').val)) : g = g' := by
  have h1 := (isometryFactor_product_readout A I π hπI hπ0 hπm s u j hTwo hs g y).2.1
  have h2 := (isometryFactor_product_readout A I π hπI hπ0 hπm s u j hTwo hs g' y').2.1
  rw [h] at h1
  exact h1.symm.trans h2

/-- An integral isometry over `K` of the diagonal Gram is an element of the isometry group. -/
theorem exists_matrixIsometryGroup_of_integral (hπ0 : π ≠ 0) (Y : M)
    (hY : Y.transpose * A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) * Y =
      A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
    (hYA : ∀ a b, Y a b ∈ A) :
    ∃ g : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))),
      A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) = Y := by
  let Gd := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let Z := integralPart A Y
  have hZ : A.subtype.mapMatrix Z = Y := mapMatrix_integralPart A hYA
  have hgram : Z.transpose * Gd * Z = Gd := by
    apply mapMatrix_injective A
    have htr : (A.subtype.mapMatrix Z).transpose = A.subtype.mapMatrix Z.transpose :=
      Matrix.ext fun _ _ => rfl
    rw [map_mul, map_mul, ← htr, hZ]
    exact hY
  have hdet : Gd.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ =>
      mul_ne_zero (pow_ne_zero _ hπ0) (Units.ne_zero _)
  have hu : IsUnit Z := isUnit_of_transpose_mul_mul_eq A hdet hgram
  refine ⟨(isometryGroupEquiv A Gd).symm ⟨Z, hu, hgram⟩, ?_⟩
  rw [show ((((isometryGroupEquiv A Gd).symm ⟨Z, hu, hgram⟩ : matrixIsometryGroup Gd) :
      (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) = Z from IsUnit.unit_spec hu, hZ]

/-- **The chart piece as a product set.** -/
theorem chartPiece_eq_tubeErrorSet_inter
    (φ : L → M) (ψ : V → V) (D : (L × V) ≃L[K] M) (z : Upper n → A) (r : ℝ) (hr0 : 0 ≤ r)
    (f : L × V → M) (hf : ∀ p, f p = φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2)))
    (a : L × V)
    (ha : a = (0, fun t => ((integralCoordinatesEquiv I π s u j hπI hTwo hs z t : A) : K)))
    (hφ : ∀ x ∈ closedBall (0 : L) r,
      (φ x).transpose * A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) *
          φ x = A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) ∧
        ∀ a b, φ x a b ∈ A)
    (hψ : ∀ y ∈ closedBall a.2 r, ∀ t : Upper n → A, (fun q => (t q : K)) = y →
      ψ y = fun q => (((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm t q : A) : K))
    (hψa : ψ a.2 = fun q => (z q : K))
    (hint : ∀ y ∈ closedBall a.2 r, ∃ t : Upper n → A, (fun q => (t q : K)) = y)
    (hbij : BijOn f (closedBall a r) (D '' closedBall (D.symm (f a)) r)) :
    D '' closedBall (D.symm (f a)) r =
        tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j
          ((fun w : V => fun q => (π : K) ^ j * w q) '' closedBall a.2 r) ∩
        isometryFactor A I π hπI hπ hπm s u j hTwo hs ⁻¹'
          {g | ∃ x ∈ closedBall (0 : L) r,
            A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) =
              φ x} ∧
      {g : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))) |
          ∃ x ∈ closedBall (0 : L) r,
            A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) =
              φ x} =
        {g : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))) |
          A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
            A.subtype.mapMatrix (gramTubeTransversal I π hπI hπm s u j hTwo hs
              (integralCoordinatesEquiv I π s u j hπI hTwo hs z)).val ∈
          D '' closedBall (D.symm (f a)) r} := by
  let Gd := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let E := integralCoordinatesEquiv I π s u j hπI hTwo hs
  have himage : f '' closedBall a r = D '' closedBall (D.symm (f a)) r := hbij.image_eq
  have hπK : (π : K) ≠ 0 := fun h => hπ (Subtype.ext h)
  have hcoord : ∀ p : L × V, p ∈ closedBall a r ↔
      p.1 ∈ closedBall (0 : L) r ∧ p.2 ∈ closedBall a.2 r := by
    intro p
    have ha1 : a.1 = 0 := by rw [ha]
    rw [mem_closedBall, mem_closedBall, mem_closedBall, Prod.dist_eq, max_le_iff, ha1]
  have key : ∀ p ∈ closedBall a r, ∃ (g : matrixIsometryGroup Gd) (t : Upper n → A),
      (fun q => (t q : K)) = p.2 ∧
      A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) = φ p.1 ∧
      f p = A.subtype.mapMatrix
        (((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) *
          (gramTubeTransversal I π hπI hπm s u j hTwo hs t).val) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (hcoord p).1 hp
    obtain ⟨t, ht⟩ := hint p.2 hp2
    obtain ⟨g, hg⟩ := exists_matrixIsometryGroup_of_integral A π s u hπ (φ p.1)
      (hφ p.1 hp1).1 (hφ p.1 hp1).2
    refine ⟨g, t, ht, hg, ?_⟩
    rw [hf, hψ p.2 hp2 t ht, map_mul, hg, mapMatrix_gramTubeTransversal A I π hπI hπm s u j hTwo hs]
  refine ⟨?_, ?_⟩
  · ext X
    constructor
    · intro hX
      rw [← himage] at hX
      obtain ⟨p, hp, rfl⟩ := hX
      obtain ⟨g, t, ht, hg, hfp⟩ := key p hp
      obtain ⟨hp1, hp2⟩ := (hcoord p).1 hp
      have hread := isometryFactor_product_readout A I π hπI hπ hπm s u j hTwo hs g t
      rw [hfp]
      refine ⟨⟨hread.1, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, hread.2.2]
        refine ⟨p.2, hp2, ?_⟩
        rw [← ht]
      · rw [Set.mem_preimage, hread.2.1]
        exact ⟨p.1, hp1, hg⟩
    · rintro ⟨⟨htube, herr⟩, hΨ⟩
      rw [Set.mem_preimage] at herr hΨ
      obtain ⟨y, hy⟩ := exists_eq_isometryFactor_mul_transversal A I π hπI hπ hπm s u j hTwo hs htube
      obtain ⟨x, hx, hgx⟩ := hΨ
      obtain ⟨w, hw, hwe⟩ := herr
      have he := (isometryFactor_product_readout A I π hπI hπ hπm s u j hTwo hs
        (isometryFactor A I π hπI hπ hπm s u j hTwo hs X) y).2.2
      rw [← hy] at he
      have hwy : w = fun q => (y q : K) := by
        funext q
        have h := congr_fun (hwe.trans he) q
        exact mul_left_cancel₀ (pow_ne_zero j hπK) h
      rw [← himage]
      refine ⟨(x, w), (hcoord (x, w)).2 ⟨hx, hw⟩, ?_⟩
      rw [hf, hψ w hw y hwy.symm, hy, map_mul, hgx,
        mapMatrix_gramTubeTransversal A I π hπI hπm s u j hTwo hs]
  · ext g
    constructor
    · rintro ⟨x, hx, hgx⟩
      rw [Set.mem_setOf_eq, ← himage, hgx, mapMatrix_gramTubeTransversal A I π hπI hπm s u j hTwo hs,
        Equiv.symm_apply_apply]
      refine ⟨(x, a.2), (hcoord (x, a.2)).2 ⟨hx, mem_closedBall_self hr0⟩, ?_⟩
      rw [hf, hψa]
    · intro hg
      rw [Set.mem_setOf_eq, ← himage] at hg
      obtain ⟨p, hp, hfp⟩ := hg
      obtain ⟨g', t, -, hg', hfp'⟩ := key p hp
      rw [hfp', ← map_mul] at hfp
      have hgg := isometry_eq_of_product_eq A I π hπI hπm s u j hTwo hs hπ g' g t
        (integralCoordinatesEquiv I π s u j hπI hTwo hs z) hfp
      refine ⟨p.1, ((hcoord p).1 hp).1, ?_⟩
      rw [← hgg]
      exact hg'

/-- **Measure of the product set.** If the Gram-error law of the chart piece `P` is
`c • μV.restrict C_r` and `P = T ∩ gramError⁻¹ C_r ∩ Ψ⁻¹ U`, then for measurable `C ⊆ C_r`
the set `T ∩ gramError⁻¹ C ∩ Ψ⁻¹ U` has mass `c · μV C`. -/
theorem measure_tubeErrorSet_inter_of_chartPiece [mM : MeasurableSpace M] [bM : BorelSpace M]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (ν : Measure M) (μV : Measure V) (P : Set M)
    (U : Set (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
    (Cr : Set V) (c : ℝ≥0∞)
    (hP : P = tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j Cr ∩
      isometryFactor A I π hπI hπ hπm s u j hTwo hs ⁻¹' U)
    (hlaw : Measure.map (upperGramError (A.subtype.mapMatrix
        (Matrix.diagonal (fun t => π ^ s t * (u t : A))))) (ν.restrict P) = c • μV.restrict Cr)
    (C : Set V) (hC : MeasurableSet C) (hCr : C ⊆ Cr) :
    ν (tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j C ∩
        isometryFactor A I π hπI hπ hπm s u j hTwo hs ⁻¹' U) = c * μV C := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  let e : M → V := upperGramError (A.subtype.mapMatrix
    (Matrix.diagonal (fun t => π ^ s t * (u t : A))))
  have hmeas : Measurable e := (continuous_upperGramError _).measurable
  have hset : tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j C ∩
      isometryFactor A I π hπI hπ hπm s u j hTwo hs ⁻¹' U = e ⁻¹' C ∩ P := by
    rw [hP]
    ext X
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, ⟨h1, hCr h2⟩, h3⟩
    · rintro ⟨h2, ⟨h1, _⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [hset, ← Measure.restrict_apply (hmeas hC), ← Measure.map_apply hmeas hC, hlaw,
    Measure.smul_apply, Measure.restrict_apply hC, Set.inter_eq_left.2 hCr, smul_eq_mul]

end Chart

section Uniform

variable [CompleteSpace K] [ProperSpace K]

theorem one_transpose_mul_diagonal_mul_one (d : Fin n → K) :
    (1 : M).transpose * Matrix.diagonal d * 1 = Matrix.diagonal d := by
  simp

/-- **Step 3 of the cover by charts (local constant).** One identity group chart `φ` serves
every integral transverse point `z`. For each `z` there is `ρ > 0` such that for
`0 < r ≤ ρ` the group piece `U_r = {g | ∃ x ∈ closedBall 0 r, g = φ x}` is measurable and,
for every measurable `C ⊆ π^j · closedBall (E z) r`, the tube matrices with Gram error in
`C` and isometry factor in `U_r` have normalized Haar mass `q^N · μL (closedBall 0 r) · μV C`,
where `N` is the sum of the row scales over the upper pairs. -/
theorem integralGramTube_chartPiece_measure_uniform
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    [mL : MeasurableSpace L] [bL : @BorelSpace L _ mL]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    [CompactSpace A]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure L) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set L) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπI : π ∈ I)
    (hπ : π ≠ 0) (hπm : π ∈ IsLocalRing.maximalIdeal A)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    [MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    [BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))] :
    ∃ φ : L → M, (φ 0 = 1 ∧ φ = gramIdentityChart (fun a => (π : K) ^ s a * ((u a : A) : K))) ∧
      ∀ z : Upper n → A, ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      MeasurableSet {g : matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))) |
        ∃ x ∈ closedBall (0 : L) r,
          A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) =
            φ x} ∧
      ∀ C : Set V, MeasurableSet C →
        C ⊆ (fun w : V => fun q => (π : K) ^ j * w q) ''
          closedBall (fun q => ((integralCoordinatesEquiv I π s u j hπI hTwo hs z q : A) : K)) r →
        ν (tubeErrorSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j C ∩
            isometryFactor A I π hπI hπ hπm s u j hTwo hs ⁻¹'
              {g | ∃ x ∈ closedBall (0 : L) r,
                A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) :
                  Matrix (Fin n) (Fin n) A) = φ x}) =
          (((LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, s t.val.1) : ℕ) : ℝ≥0∞) *
            μL (closedBall 0 r)) * μV C := by
  have h1A : ∀ a b, (1 : M) a b ∈ A := by
    intro a b
    rw [Matrix.one_apply]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have h := integralGramTube_productAtIsometry_gramErrorDVRHaar_uniform (mM := mM) (bM := bM)
    A hA hball μL μV ν hL hV hν I π hπirred hπI hna hπnorm hTwo hTwoNorm s hsorted u hu j hs
    1 h1A (one_transpose_mul_diagonal_mul_one _)
  dsimp only at h
  obtain ⟨φ, hφ0, hφev, hz⟩ := h
  refine ⟨φ, ⟨hφ0.1, by rw [hφ0.2]; funext x; exact Matrix.one_mul _⟩, fun z => ?_⟩
  have hzz := hz z
  obtain ⟨ψ, D, ρ, hψa, hψev, hstrict, hρ, hlaw⟩ := hzz
  letI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  letI : IsUltrametricDist (L × V) := ⟨by
    intro x y z
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    apply max_le
    · exact (dist_triangle_max x.1 y.1 z.1).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact (dist_triangle_max x.2 y.2 z.2).trans (max_le_max (le_max_right _ _) (le_max_right _ _))⟩
  let f : L × V → M := fun p => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
  let a : L × V := (0, fun q => ((integralCoordinatesEquiv I π s u j hπI hTwo hs z q : A) : K))
  obtain ⟨ρ', hρ', -, hbij⟩ := strictDerivative_closedBall_comparison f D a hstrict
  obtain ⟨ε₁, hε₁, hφε⟩ := Metric.eventually_nhds_iff.1 hφev
  obtain ⟨ε₂, hε₂, hψε⟩ := Metric.eventually_nhds_iff.1 hψev
  refine ⟨min (min ρ ρ') (min (min (ε₁ / 2) (ε₂ / 2)) 1),
    lt_min (lt_min hρ hρ') (lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) one_pos),
    fun r hr hrρ => ?_⟩
  have hr1 : r ≤ ρ := hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ ρ' := hrρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r < ε₁ := lt_of_le_of_lt (hrρ.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))) (half_lt_self hε₁)
  have hr4 : r < ε₂ := lt_of_le_of_lt (hrρ.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))) (half_lt_self hε₂)
  have hr5 : r ≤ 1 := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbij' := hbij a r (mem_closedBall_self hρ'.le) hr.le hr2
  have hφ' : ∀ x ∈ closedBall (0 : L) r,
      (φ x).transpose * A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) *
          φ x = A.subtype.mapMatrix (Matrix.diagonal (fun t => π ^ s t * (u t : A))) ∧
        ∀ a b, φ x a b ∈ A := by
    intro x hx
    rw [mapMatrix_diagonalGram]
    exact hφε (lt_of_le_of_lt (mem_closedBall.1 hx) hr3)
  have hψ' : ∀ y ∈ closedBall a.2 r, ∀ t : Upper n → A, (fun q => (t q : K)) = y →
      ψ y = fun q => (((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm t q : A) : K) :=
    fun y hy => hψε (lt_of_le_of_lt (mem_closedBall.1 hy) hr4)
  have hint : ∀ y ∈ closedBall a.2 r, ∃ t : Upper n → A, (fun q => (t q : K)) = y :=
    fun y hy => exists_integral_of_mem_closedBall A hball _ hr5 hy
  obtain ⟨hPeq, hUeq⟩ := chartPiece_eq_tubeErrorSet_inter A I π hπI hπ hπm s u j hTwo hs
    φ ψ D z r hr.le f (fun _ => rfl) a rfl hφ' hψ' hψa hint hbij'
  refine ⟨?_, fun C hC hCr => ?_⟩
  · rw [hUeq]
    exact measurableSet_groupPiece A _ D _ r _
  · obtain ⟨-, hmap⟩ := hlaw r hr.le hr1
    have he : upperGramError (A.subtype.mapMatrix
        (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) =
        fun X : M => fun t : Upper n =>
          (X.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * X -
            Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) t.val.1 t.val.2 := by
      rw [mapMatrix_diagonalGram]
      rfl
    exact measure_tubeErrorSet_inter_of_chartPiece A I π hπI hπ hπm s u j hTwo hs ν μV _ _ _ _
      hPeq (by rw [he]; exact hmap) C hC hCr

end Uniform

end LocalDensity.Odd.GramTransverseCoordinates
