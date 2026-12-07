import LocalDensityMass.Lattice.GramUpperImage
import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport

/-! Determinant valuation at deep Gram-congruence solutions and the image
hypothesis for Hanke's counting Hensel theorem. If the upper entries of
Xᵀ G X and G agree modulo π^K, symmetry gives full entrywise congruence
and therefore det(Xᵀ G X) ≡ det G mod π^K. If K exceeds the natural
valuation a of det G, then 2 * det(Xᵀ G X) = v * π^(a + e) for a unit v,
where 2 = u₂ * π^e. The exponents a and e are those of det G and 2 in A.
The argument does not require completeness. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Entrywise π^K congruence of square matrices gives π^K congruence of determinants. -/
theorem det_sub_dvd_of_entrywise_dvd (π : A) (K : ℕ) (H G : Matrix (Fin n) (Fin n) A)
    (h : ∀ i j, π ^ K ∣ H i j - G i j) : π ^ K ∣ H.det - G.det := by
  have hm : (Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A))).mapMatrix H =
      (Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A))).mapMatrix G := by
    ext i j
    change Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A)) (H i j) =
      Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A)) (G i j)
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j))
  have hd : Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A)) H.det =
      Ideal.Quotient.mk (Ideal.span ({π ^ K} : Set A)) G.det := by
    rw [RingHom.map_det, RingHom.map_det, hm]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)

/-- Upper-coordinate congruence of the Gram value gives the full entrywise
congruence, using the symmetry of X^t G X and of G. -/
theorem gramValue_entrywise_dvd_of_upper (π : A) (K : ℕ)
    (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ p : GramUpperIndex n,
      π ^ K ∣ L.gramUpperValue X p - L.gram p.val.1 p.val.2) (i j : Fin n) :
    π ^ K ∣ L.gramValue X i j - L.gram i j := by
  rcases le_total i j with h | h
  · exact hX ⟨(i, j), h⟩
  · have hji := hX ⟨(j, i), h⟩
    change π ^ K ∣ L.gramValue X j i - L.gram j i at hji
    rw [(L.gramValue_isSymm X).apply i j, L.gram_symmetric.apply i j] at hji
    exact hji

section DVR
variable [IsDiscreteValuationRing A]

/-- If x ≡ u π^a mod π^K with a < K and u a unit, then x is a unit times π^a. -/
theorem exists_unit_mul_pow_of_dvd_sub {π x y : A} (hπ : Irreducible π) {a K : ℕ}
    (haK : a < K) (u : Aˣ) (hy : y = u * π ^ a) (h : π ^ K ∣ x - y) :
    ∃ v : Aˣ, x = v * π ^ a := by
  obtain ⟨z, hz⟩ := h
  have hp : π ^ K = π ^ (K - a) * π ^ a := by rw [← pow_add, Nat.sub_add_cancel haK.le]
  have hx : x = ((u : A) + π ^ (K - a) * z) * π ^ a := by
    linear_combination hz + hy + z * hp
  have hm : π ^ (K - a) * z ∈ IsLocalRing.maximalIdeal A := by
    apply Ideal.mul_mem_right
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hπ.not_isUnit ((isUnit_pow_iff (by omega : K - a ≠ 0)).mp hu)
  have hunit : IsUnit ((u : A) + π ^ (K - a) * z) := by
    by_contra hn
    have h1 : (u : A) + π ^ (K - a) * z ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hn)
    have h2 : (u : A) ∈ IsLocalRing.maximalIdeal A := by
      simpa using Ideal.sub_mem _ h1 hm
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h2)) u.isUnit
  exact ⟨hunit.unit, by rw [hx, IsUnit.unit_spec]⟩

/-- At a deep upper Gram congruence solution, 2 * det(Xᵀ G X) is a unit times π^(a+e). -/
theorem gram_twice_det_eq_unit_mul_pow {π : A} (hπ : Irreducible π) {a e K : ℕ}
    (haK : a < K) (u₀ u₂ : Aˣ) (hG : L.gram.det = u₀ * π ^ a) (h2 : (2 : A) = u₂ * π ^ e)
    (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ p : GramUpperIndex n,
      π ^ K ∣ L.gramUpperValue X p - L.gram p.val.1 p.val.2) :
    ∃ v : Aˣ, 2 * (L.gramValue X).det = v * π ^ (a + e) := by
  obtain ⟨v, hv⟩ := exists_unit_mul_pow_of_dvd_sub hπ haK u₀ hG
    (det_sub_dvd_of_entrywise_dvd π K _ _ (L.gramValue_entrywise_dvd_of_upper π K X hX))
  refine ⟨u₂ * v, ?_⟩
  rw [hv, h2, pow_add, Units.val_mul]
  ring

/-- Hanke's image premise in its exact quantifier shape, on the matrix
domain: there are exponents a ≤ d, produced from the same det L.gram and 2, such
that at every integral X whose upper Gram coordinates solve the congruence modulo
π^K with K > a, every upper target c equals an upper derivative value divided by
π^d, i.e. The upper derivative at X hits π^d • c. -/
theorem gramUpperDerivative_image_of_upper_congr [CharZero A] {π : A}
    (hπ : Irreducible π) :
    ∃ a d : ℕ, a ≤ d ∧ ∀ K : ℕ, a < K → ∀ X : Matrix (Fin n) (Fin n) A,
      (∀ p : GramUpperIndex n,
        π ^ K ∣ L.gramUpperValue X p - L.gram p.val.1 p.val.2) →
      ∀ c : GramUpperIndex n → A,
        ∃ W : Matrix (Fin n) (Fin n) A, L.gramUpperDerivative X W = π ^ d • c := by
  obtain ⟨a, u₀, hG⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    L.gram_det_ne_zero hπ
  obtain ⟨e, u₂, h2⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (two_ne_zero : (2 : A) ≠ 0) hπ
  refine ⟨a, a + e, Nat.le_add_right a e, fun K haK X hX c => ?_⟩
  obtain ⟨v, hv⟩ := L.gram_twice_det_eq_unit_mul_pow hπ haK u₀ u₂ hG h2 X hX
  exact L.gramUpperDerivative_image X π (a + e) v hv c

end DVR
end LocalDensityMass.BasedLattice
