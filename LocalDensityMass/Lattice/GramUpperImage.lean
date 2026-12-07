import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramDensityStabilization

/-! Upper-coordinate image hypothesis for applying Hanke's counting Hensel
theorem to the Gram map. If 2 * det(Xᵀ G X) = u * π^s for a unit u, then for
every upper target c an explicit integral matrix W has upper derivative
π^s • c. The symmetric completion uses the same entry in both triangles,
without a factor of two. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- The symmetric matrix whose upper coordinates are the prescribed c. -/
def gramSymmOfUpper (c : GramUpperIndex n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j =>
    if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), (not_le.mp h).le⟩

/-- Symmetric completion is symmetric. -/
theorem gramSymmOfUpper_isSymm (c : GramUpperIndex n → A) :
    (gramSymmOfUpper c).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [gramSymmOfUpper, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_neg (not_le.mpr h), dif_pos h.le]
  · rfl
  · rw [dif_pos h.le, dif_neg (not_le.mpr h)]

/-- Symmetric completion returns the same upper coordinates. -/
theorem gramSymmOfUpper_upper (c : GramUpperIndex n → A)
    (p : GramUpperIndex n) :
    gramSymmOfUpper c p.val.1 p.val.2 = c p := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [gramSymmOfUpper, Matrix.of_apply, dif_pos hij]

/-- Unit-adjusted image premise: if 2 * det(Xᵀ G X) = u * π^s with u a unit, every
upper target is π^s times an upper derivative value at the same X. -/
theorem gramUpperDerivative_image (X : Matrix (Fin n) (Fin n) A) (π : A) (s : ℕ)
    (u : Aˣ) (h : 2 * (L.gramValue X).det = u * π ^ s)
    (c : GramUpperIndex n → A) :
    ∃ W : Matrix (Fin n) (Fin n) A, L.gramUpperDerivative X W = π ^ s • c := by
  refine ⟨X * (L.gramValue X).adjugate * (((u⁻¹ : Aˣ) : A) • gramSymmOfUpper c), ?_⟩
  have hS : (((u⁻¹ : Aˣ) : A) • gramSymmOfUpper c).IsSymm :=
    (gramSymmOfUpper_isSymm c).smul _
  have hd := L.gramDerivative_adjugate X _ hS
  funext p
  change L.gramDerivative X
      (X * (L.gramValue X).adjugate * (((u⁻¹ : Aˣ) : A) • gramSymmOfUpper c))
      p.val.1 p.val.2 = π ^ s * c p
  rw [hd, h, Matrix.smul_apply, Matrix.smul_apply, gramSymmOfUpper_upper,
    smul_eq_mul, smul_eq_mul]
  calc ((u : A) * π ^ s) * (((u⁻¹ : Aˣ) : A) * c p) =
        π ^ s * c p * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by ring
    _ = π ^ s * c p := by rw [Units.mul_inv, mul_one]

end LocalDensityMass.BasedLattice
