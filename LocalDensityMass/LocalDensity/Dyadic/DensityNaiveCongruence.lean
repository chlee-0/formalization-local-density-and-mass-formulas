import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonal
import Mathlib.RingTheory.LocalRing.Basic

/-! The deep Gram congruence counts are counts of naive isometry points.
The determinant depth bound constructs invertibility internally. -/
noncomputable section
open Filter Topology
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same Gram determinant survives every level beyond its valuation. -/
theorem density_gram_det_reduction_ne_zero (r : ℕ)
    (hr : IsDiscreteValuationRing.addVal A L.gram.det < (r : ℕ∞)) :
    Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) L.gram.det ≠ 0 := by
  intro hz
  have hd : D.uniformizer ^ r ∣ L.gram.det :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hv := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
  rw [D.uniformizer_irreducible.addVal_pow r] at hv
  exact (not_le_of_gt hr) hv

/-- Every deep congruence solution has an internally proved unit determinant. -/
theorem density_solution_det_isUnit (r : ℕ)
    (hr : IsDiscreteValuationRing.addVal A L.gram.det < (r : ℕ∞))
    (x : CongruenceSolutions D L r) : IsUnit x.val.det := by
  let R := CongruenceRing D.uniformizer r
  let q : A →+* R := Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r})
  have hc : q L.gram.det ≠ 0 := L.density_gram_det_reduction_ne_zero D r hr
  letI : Nontrivial R := nontrivial_of_ne (q L.gram.det) 0 hc
  letI : IsLocalRing R := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have he : x.val.det * q L.gram.det * x.val.det = q L.gram.det := by
    have he0 := congrArg Matrix.det x.property
    simp only [Matrix.det_mul,Matrix.det_transpose] at he0
    change x.val.det * (q.mapMatrix L.gram).det * x.val.det = (q.mapMatrix L.gram).det at he0
    rwa [←q.map_det L.gram] at he0
  have he' : q L.gram.det * x.val.det ^ 2 = q L.gram.det := by
    calc
      q L.gram.det * x.val.det ^ 2 = x.val.det * q L.gram.det * x.val.det := by ring
      _ = q L.gram.det := he
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x.val.det ^ 2) with hu | hu
  · exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hu
  · have hz : (1 - x.val.det ^ 2) * q L.gram.det = 0 := by
      calc
        (1 - x.val.det ^ 2) * q L.gram.det = q L.gram.det - q L.gram.det * x.val.det ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr he'.symm
    exact (hc (hu.mul_left_cancel (by simpa using hz))).elim

/-- Supply both inverse arrays from each deep solution. -/
def densitySolutionPoint (r : ℕ)
    (hr : IsDiscreteValuationRing.addVal A L.gram.det < (r : ℕ∞))
    (x : CongruenceSolutions D L r) :
    NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r) where
  matrix := x.val
  inverse := x.val⁻¹
  mul_inverse := Matrix.mul_nonsing_inv _ (L.density_solution_det_isUnit D r hr x)
  inverse_mul := Matrix.nonsing_inv_mul _ (L.density_solution_det_isUnit D r hr x)
  gram_eq := x.property

/-- The source all-matrix solution set and same naive isometry points are equivalent. -/
def densitySolutionsEquivNaivePoints (r : ℕ)
    (hr : IsDiscreteValuationRing.addVal A L.gram.det < (r : ℕ∞)) :
    CongruenceSolutions D L r ≃ NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r) where
  toFun := L.densitySolutionPoint D r hr
  invFun p := ⟨p.matrix,p.gram_eq⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    apply NaiveOrthogonal.Point.ext L.gram
    · rfl
    · change p.matrix⁻¹ = p.inverse
      calc
        p.matrix⁻¹ = p.matrix⁻¹ * 1 := (mul_one _).symm
        _ = p.matrix⁻¹ * (p.matrix * p.inverse) := by rw [p.mul_inverse]
        _ = (p.matrix⁻¹ * p.matrix) * p.inverse := (mul_assoc _ _ _).symm
        _ = p.inverse := by
          rw [Matrix.nonsing_inv_mul _
            (L.density_solution_det_isUnit D r hr ⟨p.matrix,p.gram_eq⟩),one_mul]

/-- The density's count equals the naive point count at deep levels. -/
theorem density_congruenceCount_eq_naive_card (r : ℕ)
    (hr : IsDiscreteValuationRing.addVal A L.gram.det < (r : ℕ∞)) :
    congruenceCount D L r =
      Nat.card (NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r)) :=
  Nat.card_congr (L.densitySolutionsEquivNaivePoints D r hr)
/-- The same count comparison holds eventually, with the depth supplied internally. -/
theorem density_congruenceCount_eventually_eq_naive_card :
    ∀ᶠ r : ℕ in Filter.atTop, congruenceCount D L r =
      Nat.card (NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r)) := by
  have hd : L.gram.det ≠ 0 := by
    intro hz
    apply L.generic_det_ne_zero
    calc
      (L.gram.map (algebraMap A F)).det = algebraMap A F L.gram.det :=
        ((algebraMap A F).map_det L.gram).symm
      _ = 0 := by rw [hz,map_zero]
  obtain ⟨k,u,hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd D.uniformizer_irreducible
  have hv := IsDiscreteValuationRing.addVal_def L.gram.det u D.uniformizer_irreducible k hk
  apply Filter.eventually_atTop.mpr
  refine ⟨k+1,fun r hr => L.density_congruenceCount_eq_naive_card D r ?_⟩
  rw [hv]
  exact_mod_cast Nat.lt_of_succ_le hr

/-- The density limit can use naive points after the proved finite prefix. -/
theorem density_hasLocalDensity_iff_naive (β : ℝ) :
    HasLocalDensity D L β ↔ Filter.Tendsto
      (fun r : ℕ => (1/2 : ℝ) *
        ((Fintype.card κ : ℝ) ^ (-((r * orthogonalDimension n : ℕ) : ℤ)) *
          (Nat.card (NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r)) : ℝ)))
      Filter.atTop (nhds β) := by
  have he : densitySequence D L =ᶠ[Filter.atTop]
      (fun r : ℕ => (1/2 : ℝ) *
        ((Fintype.card κ : ℝ) ^ (-((r * orthogonalDimension n : ℕ) : ℤ)) *
          (Nat.card (NaiveOrthogonal.Point L.gram (CongruenceRing D.uniformizer r)) : ℝ))) :=
    (L.density_congruenceCount_eventually_eq_naive_card D).mono
      (fun r h => by simp only [densitySequence,unhalvedDensitySequence,h])
  exact Filter.tendsto_congr' he
end LocalDensityMass.BasedLattice

