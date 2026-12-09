import LocalDensityMass.LocalDensity.Basic.CountingSupport
import LocalDensityMass.LocalDensity.Odd.WeightedGramCongruenceDefects

/-! Every ordinary solution on the grouped Gram lifts to the
weighted determinant open above the attained scales. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π) {r : ℕ}

local notation "R" => CongruenceRing π r
local notation "M" => Matrix J.GroupedIndex J.GroupedIndex
local notation "t" => algebraMap A R π

/-- Every matrix preserving the grouped Gram over the congruence
quotient is a unit at precision strictly above the attained scales. -/
theorem groupedGramCongruence_isUnit (hπ : π ≠ 0)
    (hscale : ∀ i : J.ScaleIndex, i.val < r) (X : M R)
    (hX : Xᵀ * J.groupedGram R * X = J.groupedGram R) : IsUnit X := by
  classical
  let q : A →+* R := Ideal.Quotient.mk _
  choose y hy using fun a b : J.GroupedIndex => Ideal.Quotient.mk_surjective (X a b)
  let Y : M A := y
  have hY : q.mapMatrix Y = X := by
    ext a b
    exact hy a b
  let G := J.groupedGram A
  have hG : q.mapMatrix G = J.groupedGram R := by
    change (J.groupedGram A).map q = _
    simp only [groupedGram, Matrix.diagonal_map (map_zero q), Algebra.algebraMap_self_apply,
      map_mul, map_pow] <;> rfl
  have hreduce : q.mapMatrix (Yᵀ * G * Y) = q.mapMatrix G := by
    rw [map_mul, map_mul]
    change (q.mapMatrix Y)ᵀ * q.mapMatrix G * q.mapMatrix Y = q.mapMatrix G
    rwa [hY, hG]
  have hdiv (a b : J.GroupedIndex) :
      ∃ z : A, (Yᵀ * G * Y - G) a b = π ^ r * z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q.mapMatrix (Yᵀ * G * Y - G) a b = 0
    simp only [map_sub, hreduce, sub_self, Matrix.zero_apply]
  choose z hz using hdiv
  let C : M A := fun a b =>
    π ^ (r - a.1.val - 1) * (↑(J.unit a.2.val)⁻¹ : A) * z a b
  have hD : Yᵀ * G * Y - G = G * (π • C) := by
    ext a b
    rw [hz a b]
    simp only [G, groupedGram, Matrix.diagonal_mul, Algebra.algebraMap_self_apply]
    change π ^ r * z a b = (π ^ a.1.val * (J.unit a.2.val : A)) *
      (π * (π ^ (r - a.1.val - 1) * (↑(J.unit a.2.val)⁻¹ : A) * z a b))
    have hpow : π ^ r = π ^ a.1.val * (π * π ^ (r - a.1.val - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      have := hscale a.1
      omega
    rw [hpow]
    calc
      _ = (π ^ a.1.val * (π * π ^ (r - a.1.val - 1))) *
          ((J.unit a.2.val : A) * ↑(J.unit a.2.val)⁻¹) * z a b := by
        rw [Units.mul_inv, mul_one]
      _ = _ := by ring
  have hfactor : Yᵀ * G * Y = G * (1 + π • C) := by
    rw [mul_add, mul_one, ← hD]
    abel
  have hGdet : G.det ≠ 0 := by
    simp only [G, groupedGram, Matrix.det_diagonal, Algebra.algebraMap_self_apply]
    exact Finset.prod_ne_zero_iff.mpr fun a _ =>
      mul_ne_zero (pow_ne_zero _ hπ) (Units.ne_zero _)
  have hdet := congrArg Matrix.det hfactor
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  have hsquare : Y.det ^ 2 = (1 + π • C).det := by
    apply mul_left_cancel₀ hGdet
    calc
      G.det * Y.det ^ 2 = Y.det * G.det * Y.det := by ring
      _ = _ := hdet
  have hmap : q.mapMatrix (π • C) = t • q.mapMatrix C := by
    ext a b
    exact map_mul q _ _
  have hN : IsUnit (q.mapMatrix (1 + π • C)) := by
    have hnil : IsNilpotent (t • q.mapMatrix C) := by
      refine ⟨r, ?_⟩
      rw [smul_pow, congruenceRing_uniformizer_pow_eq_zero π (le_refl r), zero_smul]
    rw [map_add, map_one, hmap]
    exact hnil.isUnit_one_add
  have hdetUnit := (Matrix.isUnit_iff_isUnit_det _).mp hN
  have hdetX : q Y.det = X.det := by
    rw [q.map_det]
    exact congrArg Matrix.det hY
  rw [← q.map_det (1 + π • C), ← hsquare, map_pow, hdetX] at hdetUnit
  exact (Matrix.isUnit_iff_isUnit_det X).mpr ((isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hdetUnit)

private theorem exists_weightedEntry (hπ : π ≠ 0) {i j : ℕ} (hij : i ≤ j)
    (hjr : j ≤ r) (u : Rˣ) (v x y : R) (he : t ^ i * (u * x) = t ^ j * (v * y)) :
    ∃ w : R, t ^ (j - i) * w = x := by
  have hj : t ^ j = t ^ i * t ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  have hd : t ^ i * (u * x - t ^ (j - i) * (v * y)) = 0 := by
    rw [mul_sub, he, hj, mul_assoc, sub_self]
  obtain ⟨z, hz⟩ :=
    (congruenceRing_pow_mul_eq_zero_iff hπ (hij.trans hjr) _).mp hd
  have hp : t ^ (r - i) = t ^ (j - i) * t ^ (r - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hsum : u * x = t ^ (j - i) * (v * y + t ^ (r - j) * z) := by
    calc
      _ = (u * x - t ^ (j - i) * (v * y)) + t ^ (j - i) * (v * y) := by ring
      _ = _ := by rw [hz, hp, mul_add, mul_assoc, add_comm]
  refine ⟨(↑u⁻¹ : R) * (v * y + t ^ (r - j) * z), ?_⟩
  calc
    _ = (↑u⁻¹ : R) * (t ^ (j - i) * (v * y + t ^ (r - j) * z)) := by ring
    _ = (↑u⁻¹ : R) * (u * x) := by rw [← hsum]
    _ = x := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Every Gram solution has a preimage under the weighted
endomorphism map at precision strictly above the attained scales. -/
theorem exists_weightedEnd_groupedGramCongruence (hπ : π ≠ 0)
    (hscale : ∀ i : J.ScaleIndex, i.val < r) (X : M R)
    (hX : Xᵀ * J.groupedGram R * X = J.groupedGram R) :
    ∃ W : J.WeightedEndCoordinates R, J.weightedEnd (J.weightedEndEntries W) = X := by
  classical
  let hU := J.groupedGramCongruence_isUnit hπ hscale X hX
  let V : M R := ↑hU.unit⁻¹
  let G := J.groupedGram R
  have hXV : X * V = 1 := hU.mul_val_inv
  have hAdj : G * X = Vᵀ * G := by
    calc
      G * X = (Vᵀ * Xᵀ) * G * X := by
        rw [← Matrix.transpose_mul, hXV, Matrix.transpose_one, one_mul]
      _ = Vᵀ * (Xᵀ * G * X) := by simp only [mul_assoc]
      _ = Vᵀ * G := by rw [hX]
  have hentry (a b : J.GroupedIndex) :
      ∃ w : R, t ^ (b.1.val - a.1.val) * w = X a b := by
    by_cases h : a.1.val ≤ b.1.val
    · have hEq := congrFun (congrFun hAdj a) b
      simp only [G, groupedGram, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.transpose_apply] at hEq
      let u := Units.map (algebraMap A R).toMonoidHom (J.unit a.2.val)
      let v := algebraMap A R (J.unit b.2.val : A)
      refine exists_weightedEntry hπ h (hscale b.1).le u v (X a b) (V b a) ?_
      calc
        t ^ a.1.val * (u * X a b) = (t ^ a.1.val * u) * X a b := by ring
        _ = V b a * (t ^ b.1.val * v) := hEq
        _ = t ^ b.1.val * (v * V b a) := by ring
    · exact ⟨X a b, by rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), pow_zero, one_mul]⟩
  choose w hw using hentry
  refine ⟨fun i j a b => w ⟨i, a⟩ ⟨j, b⟩, ?_⟩
  ext a b
  exact hw a b

/-- At the strict cutoff, the weighted determinant is a unit for every
weighted array whose ordinary matrix preserves the grouped Gram. -/
theorem weightedUnitDet_isUnit_of_groupedGramCongruence
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] (hπ : Irreducible π)
    (hscale : ∀ i : J.ScaleIndex, i.val < r) (W : J.WeightedEndCoordinates R)
    (hW : (J.weightedEnd (J.weightedEndEntries W))ᵀ * J.groupedGram R *
        J.weightedEnd (J.weightedEndEntries W) = J.groupedGram R) :
    IsUnit (J.weightedUnitDet (J.weightedEndEntries W)) := by
  classical
  let B := J.WeightedEndCoordinates R
  have hdepth (i j : J.ScaleIndex) (x : R) (hx : t ^ max i.val j.val * x = 0) :
      ∃ y : R, x = t ^ 1 * y := by
    have hs : max i.val j.val < r := max_lt (hscale i) (hscale j)
    obtain ⟨z, hz⟩ := (congruenceRing_pow_mul_eq_zero_iff hπ.ne_zero hs.le x).mp hx
    refine ⟨t ^ (r - max i.val j.val - 1) * z, ?_⟩
    have hsub : r - max i.val j.val = 1 + (r - max i.val j.val - 1) := by omega
    calc
      x = t ^ (r - max i.val j.val) * z := hz
      _ = t ^ 1 * (t ^ (r - max i.val j.val - 1) * z) := by
        conv_lhs => rw [hsub, pow_add, mul_assoc]
  have hnil : IsNilpotent (J.weightedGramDefect W) :=
    ⟨r + 1, J.admissibleWeightedGramDefect_pow_eq_zero 1 r hdepth
      (congruenceRing_uniformizer_pow_eq_zero π (by omega)) _
      ((J.admissibleWeightedGramDefect_iff W).mpr hW)⟩
  let Wadj : B := J.weightedAdjoint (J.weightedEndEntries W)
  have hnorm : 1 + J.weightedGramDefect W = Wadj * W := by
    change 1 + (Wadj * W - 1) = _
    abel
  have hunit : IsUnit (Wadj * W) := hnorm ▸ hnil.isUnit_one_add
  let U : B := (↑hunit.unit⁻¹ : B) * Wadj
  have hUW : U * W = 1 := by
    change ((↑hunit.unit⁻¹ : B) * Wadj) * W = 1
    rw [mul_assoc]
    exact hunit.val_inv_mul
  have : Finite R := LocalDensityMass.Hanke.DVR.finite_quot_pow π hπ r
  have : Finite B := by
    change Finite (J.BlockCoordinates R)
    infer_instance
  have hinj : Function.Injective (fun Y : B => W * Y) := by
    intro x y hxy
    have h := congrArg (fun Y : B => U * Y) hxy
    simpa only [← mul_assoc, hUW, one_mul] using h
  obtain ⟨V, hWV⟩ := Finite.surjective_of_injective hinj (1 : B)
  change W * V = 1 at hWV
  have hVU : V = U := by rw [← one_mul V, ← hUW, mul_assoc, hWV, mul_one]
  refine (J.weightedUnitDet_isUnit_iff _).mpr
    ⟨J.weightedEndEntries V, congrArg (fun Y : B => J.weightedEndEntries Y) hWV, ?_⟩
  rw [hVU]
  exact congrArg (fun Y : B => J.weightedEndEntries Y) hUW

end LocalDensity.Odd.JordanBasis
