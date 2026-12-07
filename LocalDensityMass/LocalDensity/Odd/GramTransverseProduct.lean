import LocalDensityMass.LocalDensity.Odd.GramTransverseAdic
import LocalDensityMass.LocalDensity.Odd.GramStabilizerSortedIntegralPoints
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Topology.Instances.Matrix

/-! Algebraic factorization of the odd Gram tube using the upper-triangular inverse. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] {n : ℕ}

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private def gram (G U : Mat n R) : Mat n R := Uᵀ * G * U

/-- The whole integral tube cut out by the upper entries of the Gram error. -/
def GramTube (G : Mat n R) (π : R) (j : ℕ) :=
  {X : Mat n R // ∀ p : Upper n, π ^ j ∣ (gram G X - G) p.val.1 p.val.2}

private theorem gram_mul (G X U : Mat n R) : gram G (X * U) = gram (gram G X) U := by
  unfold gram
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem gram_transpose {G : Mat n R} (hG : Gᵀ = G) (X : Mat n R) :
    (gram G X)ᵀ = gram G X := by
  simp only [gram, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]

private theorem gram_eq_of_upper {G X U : Mat n R} (hG : Gᵀ = G)
    (h : ∀ p : Upper n, (gram G X - G) p.val.1 p.val.2 =
      (gram G U - G) p.val.1 p.val.2) : gram G X = gram G U := by
  have hupper (a b : Fin n) (hab : a ≤ b) : gram G X a b = gram G U a b :=
    sub_left_inj.mp (h ⟨(a, b), hab⟩)
  ext a b
  by_cases hab : a ≤ b
  · exact hupper a b hab
  · calc
      gram G X a b = gram G X b a :=
        (congrFun (congrFun (gram_transpose hG X) b) a)
      _ = gram G U b a := hupper b a (le_of_not_ge hab)
      _ = gram G U a b :=
        (congrFun (congrFun (gram_transpose hG U) b) a).symm

private theorem unit_of_gram_eq {G X : Mat n R} (hdet : G.det ≠ 0)
    (h : gram G X = G) : IsUnit X := by
  apply (Matrix.isUnit_iff_isUnit_det X).mpr
  have hh := congrArg Matrix.det h
  simp only [gram, Matrix.det_mul, Matrix.det_transpose] at hh
  have hsq : X.det * X.det = 1 := by
    apply mul_left_cancel₀ hdet
    calc
      G.det * (X.det * X.det) = X.det * G.det * X.det := by ring
      _ = G.det := hh
      _ = G.det * 1 := (mul_one _).symm
  have hunit : IsUnit (X.det * X.det) := by rw [hsq]; exact isUnit_one
  exact isUnit_of_mul_isUnit_left hunit

private theorem transverse_unit (π : R) (hπ : π ∈ IsLocalRing.maximalIdeal R)
    (s : Fin n → ℕ) (j : ℕ) (hs : ∀ t, s t < j) (z : Upper n → R) :
    IsUnit (1 + scaledUpper π s j z) := by
  let q := IsLocalRing.residue R
  have hq : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have ht : (scaledUpper π s j z).map q = 0 := by
    ext a b
    change q (π ^ (j - s a) * upperEntry z a b) = 0
    rw [map_mul, map_pow, hq, zero_pow (by have := hs a; omega), zero_mul]
  have hmap : (1 + scaledUpper π s j z).map q = 1 := by
    rw [Matrix.map_add q (map_add q), ht, add_zero, Matrix.map_one _ (map_zero _) (map_one _)]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change q ((1 + scaledUpper π s j z).det) ≠ 0
  rw [q.map_det]
  change ((1 + scaledUpper π s j z).map q).det ≠ 0
  rw [hmap, Matrix.det_one]
  exact one_ne_zero

variable (I : Ideal R) [IsAdicComplete I R] (π : R) (hπI : π ∈ I)
  (hπ : π ≠ 0) (hπm : π ∈ IsLocalRing.maximalIdeal R)
  (s : Fin n → ℕ) (u : Fin n → Rˣ) (j : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j)

/-- The upper triangular transversal. Its parameter is the literal error
divided by π^j in each upper entry. -/
def gramTubeTransversal (y : Upper n → R) : (Mat n R)ˣ :=
  (transverse_unit π hπm s j hs
    ((integralCoordinatesEquiv I π s u j hπI hTwo hs).symm y)).unit

private theorem gramTubeTransversal_error (y : Upper n → R) (p : Upper n) :
    let G := Matrix.diagonal (fun t => π ^ s t * (u t : R))
    (gram G (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val - G) p.val.1 p.val.2 =
      π ^ j * y p :=
  integralCoordinatesEquiv_gram_error_entry I π s u j hπI hTwo hs y p

/-- Multiplication by the unit isometries of the diagonal Gram and
the upper transversal parametrizes every integral Gram-tube matrix. -/
def gramTubeProductEquiv :
    let G := Matrix.diagonal (fun t => π ^ s t * (u t : R))
    {g : Mat n R // IsUnit g ∧ gᵀ * G * g = G} × (Upper n → R) ≃ GramTube G π j := by
  intro G
  let T := gramTubeTransversal I π hπI hπm s u j hTwo hs
  have hT (y : Upper n → R) (p : Upper n) :
      (gram G (T y).val - G) p.val.1 p.val.2 = π ^ j * y p :=
    gramTubeTransversal_error I π hπI hπm s u j hTwo hs y p
  have hsymm : Gᵀ = G := Matrix.diagonal_transpose _
  have hdet : G.det ≠ 0 := by
    rw [show G = Matrix.diagonal (fun t => π ^ s t * (u t : R)) from rfl, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => mul_ne_zero (pow_ne_zero _ hπ) (Units.ne_zero _)
  refine Equiv.ofBijective (fun p => ⟨p.1.val * (T p.2).val, ?_⟩) ⟨?_, ?_⟩
  · intro q
    have hg : gram G p.1.val = G := p.1.property.2
    rw [gram_mul, hg, hT]
    exact dvd_mul_right _ _
  · rintro ⟨g,y⟩ ⟨k,z⟩ h
    have hh : g.val * (T y).val = k.val * (T z).val := congrArg Subtype.val h
    have hg : gram G g.val = G := g.property.2
    have hk : gram G k.val = G := k.property.2
    have hgram : gram G (T y).val = gram G (T z).val := by
      calc
        gram G (T y).val = gram G (g.val * (T y).val) := by rw [gram_mul, hg]
        _ = gram G (k.val * (T z).val) := congrArg (gram G) hh
        _ = gram G (T z).val := by rw [gram_mul, hk]
    have hyz : y = z := by
      funext p
      apply mul_left_cancel₀ (pow_ne_zero j hπ)
      rw [← hT y p, ← hT z p, hgram]
    subst z
    apply Prod.ext
    · apply Subtype.ext
      have hc := congrArg (fun X : Mat n R => X * ↑(T y)⁻¹) hh
      simpa only [Matrix.mul_assoc, (T y).mul_inv, mul_one] using hc
    · rfl
  · intro X
    let y (p : Upper n) := Classical.choose (X.property p)
    have hy (p : Upper n) : (gram G X.val - G) p.val.1 p.val.2 = π ^ j * y p :=
      Classical.choose_spec (X.property p)
    have hgram : gram G X.val = gram G (T y).val :=
      gram_eq_of_upper hsymm fun p => (hy p).trans (hT y p).symm
    let V : Mat n R := ↑(T y)⁻¹
    let g := X.val * V
    have hinv : (T y).val * V = 1 := (T y).mul_inv
    have hinv' : V * (T y).val = 1 := (T y).inv_mul
    have hg : gram G g = G := by
      change gram G (X.val * V) = G
      rw [gram_mul, hgram, ← gram_mul, hinv]
      simp [gram]
    refine ⟨(⟨g, unit_of_gram_eq hdet hg, hg⟩, y), ?_⟩
    apply Subtype.ext
    change (X.val * V) * (T y).val = X.val
    rw [Matrix.mul_assoc, hinv', mul_one]

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

instance gramTubeTopologicalSpace (G : Mat n R) (π : R) (j : ℕ) :
    TopologicalSpace (GramTube G π j) := by
  unfold GramTube
  infer_instance

instance gramTubeT2Space [T2Space R] (G : Mat n R) (π : R) (j : ℕ) :
    T2Space (GramTube G π j) := by
  unfold GramTube
  infer_instance

private theorem continuous_gram (G : Mat n R) : Continuous (gram G) := by
  unfold gram
  exact (continuous_id.matrix_transpose.mul continuous_const).mul continuous_id

/-- The matrix tube is open when the receiving scalar congruence ideal is open. -/
theorem isOpen_gramTube (G : Mat n R) (π : R) (j : ℕ)
    (hopen : IsOpen {a : R | π ^ j ∣ a}) :
    IsOpen {X : Mat n R | ∀ p : Upper n, π ^ j ∣ (gram G X - G) p.val.1 p.val.2} := by
  let error (p : Upper n) (X : Mat n R) : R := (gram G X - G) p.val.1 p.val.2
  have heq :
      {X : Mat n R | ∀ p : Upper n, π ^ j ∣ error p X} =
        ⋂ p : Upper n, error p ⁻¹' {a : R | π ^ j ∣ a} := by
    ext X
    simp
  change IsOpen {X : Mat n R | ∀ p : Upper n, π ^ j ∣ error p X}
  rw [heq]
  apply isOpen_iInter_of_finite
  intro p
  exact hopen.preimage ((continuous_apply p.val.2).comp
    ((continuous_apply p.val.1).comp ((continuous_gram G).sub continuous_const)))

private theorem continuous_upperEntry (a b : Fin n) :
    Continuous (fun z : Upper n → R => upperEntry z a b) := by
  by_cases h : a ≤ b
  · simpa only [upperEntry, dif_pos h] using (continuous_apply (⟨(a, b), h⟩ : Upper n))
  · simpa only [upperEntry, dif_neg h] using
      (continuous_const : Continuous (fun _ : Upper n → R => (0 : R)))

private theorem continuous_normalizedCoordinates :
    Continuous (normalizedCoordinates π s u j) := by
  unfold normalizedCoordinates normalizedMap nonlinear
  apply continuous_pi
  intro q
  refine (continuous_const.mul (continuous_apply q)).add ?_
  exact continuous_finsetSum _ fun t _ => continuous_const.mul
    ((continuous_upperEntry t q.val.1).mul (continuous_upperEntry t q.val.2))

variable [CompactSpace R] [T2Space R]

/-- The Gram-tube product is a homeomorphism for the matrix subspace
topologies over a compact Hausdorff topological coefficient ring. -/
def gramTubeProductHomeomorph :
    let G := Matrix.diagonal (fun t => π ^ s t * (u t : R))
    {g : Mat n R // IsUnit g ∧ gᵀ * G * g = G} × (Upper n → R) ≃ₜ GramTube G π j := by
  intro G
  have hdet : G.det ≠ 0 := by
    change (Matrix.diagonal (fun t => π ^ s t * (u t : R))).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => mul_ne_zero (pow_ne_zero _ hπ) (Units.ne_zero _)
  have hclosed : IsClosed {g : Mat n R | IsUnit g ∧ gram G g = G} := by
    have heq : {g : Mat n R | IsUnit g ∧ gram G g = G} = {g : Mat n R | gram G g = G} := by
      ext g
      exact ⟨fun h => h.2, fun h => ⟨unit_of_gram_eq hdet h, h⟩⟩
    rw [heq]
    exact isClosed_eq (continuous_gram G) continuous_const
  letI : CompactSpace (Mat n R) := inferInstanceAs (CompactSpace (Fin n → Fin n → R))
  letI : CompactSpace {g : Mat n R // IsUnit g ∧ gᵀ * G * g = G} :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  let E := integralCoordinatesEquiv I π s u j hπI hTwo hs
  have hE : Continuous E := continuous_normalizedCoordinates π s u j
  have hEinv : Continuous E.symm :=
    (E.toHomeomorphOfContinuousClosed hE hE.isClosedMap).symm.continuous
  have hscale : Continuous (scaledUpper π s j : (Upper n → R) → Mat n R) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact continuous_const.mul (continuous_upperEntry a b)
  have hT : Continuous (fun y => (gramTubeTransversal I π hπI hπm s u j hTwo hs y).val) :=
    continuous_const.add (hscale.comp hEinv)
  let P := gramTubeProductEquiv I π hπI hπ hπm s u j hTwo hs
  have hP : Continuous P := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul (hT.comp continuous_snd)
  exact P.toHomeomorphOfContinuousClosed hP hP.isClosedMap

@[simp] theorem gramTubeProductHomeomorph_toEquiv :
    (gramTubeProductHomeomorph I π hπI hπ hπm s u j hTwo hs).toEquiv =
      gramTubeProductEquiv I π hπI hπ hπm s u j hTwo hs := rfl

end Topology

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open GramTransverseCoordinates

variable {A F : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} {L : BasedLattice A F n}
  {π : A} (J : JordanBasis L π)

/-- The product with the represented integral stabilizer, in the
precise scale-sorted basis used by the transverse error formula. -/
def sortedGramTubeProductEquiv (I : Ideal A) [IsAdicComplete I A]
    (hπI : π ∈ I) (hπ : π ≠ 0) (hπm : π ∈ IsLocalRing.maximalIdeal A)
    (j : ℕ) (hTwo : IsUnit (2 : A)) (hs : ∀ i, J.scale i < j) :
    ((J.GramStabilizerAlgebra →ₐ[A] A) × (Upper n → A)) ≃ GramTube (J.sortedGram A) π j := by
  let s := J.scale ∘ Tuple.sort J.scale
  let u := J.unit ∘ Tuple.sort J.scale
  let G := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  have hG : J.sortedGram A = G := by
    unfold sortedGram
    rw [J.gram_in_sorted_scale_basis]
    ext a b
    exact Algebra.algebraMap_self_apply _
  have e : {g : Matrix (Fin n) (Fin n) A // IsUnit g ∧ gᵀ * G * g = G} × (Upper n → A) ≃
      GramTube G π j := gramTubeProductEquiv I π hπI hπ hπm s u j hTwo
        (fun t => hs (Tuple.sort J.scale t))
  rw [← hG] at e
  let hreg : IsLeftRegular (algebraMap A A π) := by
    rw [Algebra.algebraMap_self_apply]
    exact (IsRegular.of_ne_zero hπ).left
  exact ((J.gramStabilizerSortedEquiv hreg).prodCongr (Equiv.refl _)).trans e

end LocalDensity.Odd.JordanBasis
