import LocalDensityMass.Lattice.GramDetValuation
import LocalDensityMass.LocalDensity.Basic.CountingHensel
import QuadFormsKB.LocalDensity.FormDensityHensel

/-! Hanke's counting Hensel recurrence for the Gram map. Flatten the
integral matrix domain to Fin n × Fin n, read X^t G X in its upper
coordinates without doubling off-diagonal entries, and use its integral
derivative. The image hypothesis follows from the determinant valuation:
a ≤ d gives a < K if 2d + 1 ≤ K. The residue field comes from the dyadic
base D. The multiplied recurrence is stated on Hanke's subtypes of
solutions defined by chosen lifts. -/
noncomputable section
namespace LocalDensityMass

/-- The finite canonical residue field of A follows from the dyadic base.
Same statement as `DyadicBase.residueField_finite` (SmoothFiniteResiduePointLifting),
restated here from the same `quotient_finite` to avoid a 197-module import closure. -/
theorem DyadicBase.residueField_finite_of_quotientOne {A κ : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
    (D : DyadicBase A κ) : Finite (IsLocalRing.ResidueField A) := by
  haveI := D.quotient_finite 1
  have heq : Ideal.span {D.uniformizer ^ 1} = IsLocalRing.maximalIdeal A := by
    rw [pow_one, D.uniformizer_irreducible.maximalIdeal_eq]
  exact Finite.of_equiv _ (Ideal.quotEquivOfEq heq).toEquiv

namespace BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Flattened matrix coordinates indexed by Fin n × Fin n. -/
def gramFlatMatrix (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => x (i, j)

/-- The flattening is A-linear. -/
def gramFlatLinear : (Fin n × Fin n → A) →ₗ[A] Matrix (Fin n) (Fin n) A where
  toFun := gramFlatMatrix
  map_add' x y := by ext i j; rfl
  map_smul' a x := by ext i j; rfl

/-- Every integral matrix is a flattened vector. -/
theorem gramFlatMatrix_unflatten (W : Matrix (Fin n) (Fin n) A) :
    gramFlatMatrix (fun p : Fin n × Fin n => W p.1 p.2) = W := by
  ext i j; rfl

/-- The upper coordinates of the same Gram matrix are the target. -/
def gramUpperTarget : GramUpperIndex n → A :=
  fun p => L.gram p.val.1 p.val.2

/-- The flattened Gram map in upper coordinates. -/
def gramFlatValue (x : Fin n × Fin n → A) : GramUpperIndex n → A :=
  L.gramUpperValue (gramFlatMatrix x)

/-- The flattened integral derivative. -/
def gramFlatDerivative (x : Fin n × Fin n → A) :
    (Fin n × Fin n → A) →ₗ[A] (GramUpperIndex n → A) :=
  (L.gramUpperDerivative (gramFlatMatrix x)).comp gramFlatLinear

/-- The flattened map satisfies Hanke's exact quadratic Taylor law. -/
theorem gramFlatValue_taylor (x w : Fin n × Fin n → A) (c : A) :
    L.gramFlatValue (x + c • w) = L.gramFlatValue x +
      c • L.gramFlatDerivative x w + c ^ 2 • L.gramFlatValue w := by
  have h : gramFlatMatrix (x + c • w) =
      gramFlatMatrix x + c • gramFlatMatrix w := by
    ext i j; rfl
  change L.gramUpperValue (gramFlatMatrix (x + c • w)) =
    L.gramUpperValue (gramFlatMatrix x) +
      c • L.gramUpperDerivative (gramFlatMatrix x) (gramFlatMatrix w) +
      c ^ 2 • L.gramUpperValue (gramFlatMatrix w)
  rw [h]
  exact L.gramUpperValue_taylor _ _ c

/-- Hanke's image premise for the flattened map, with the exponents of the accepted
matrix-domain endpoint. -/
theorem gramFlat_image [IsDiscreteValuationRing A] [CharZero A] {π : A}
    (hπ : Irreducible π) :
    ∃ a d : ℕ, a ≤ d ∧ ∀ K : ℕ, a < K → ∀ x : Fin n × Fin n → A,
      (∀ j, π ^ K ∣ L.gramFlatValue x j - L.gramUpperTarget j) →
      ∀ c : GramUpperIndex n → A,
        ∃ w : Fin n × Fin n → A, L.gramFlatDerivative x w = π ^ d • c := by
  obtain ⟨a, d, had, himg⟩ := L.gramUpperDerivative_image_of_upper_congr hπ
  refine ⟨a, d, had, fun K haK x hx c => ?_⟩
  obtain ⟨W, hW⟩ := himg K haK (gramFlatMatrix x) hx c
  refine ⟨fun p => W p.1 p.2, ?_⟩
  change L.gramUpperDerivative (gramFlatMatrix x)
    (gramFlatMatrix fun p : Fin n × Fin n => W p.1 p.2) = π ^ d • c
  rw [gramFlatMatrix_unflatten]
  exact hW

/-- Hanke's multiplied counting recurrence for the Gram map at every deep
level, over the dyadic base D. The counts are Hanke's chosen-lift solution
subtypes of the flattened map with target the same upper Gram coordinates. -/
theorem gram_recurrence [IsDiscreteValuationRing A] [CharZero A]
    {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ) :
    ∃ d : ℕ, ∀ K : ℕ, 2 * d + 1 ≤ K →
      Nat.card {x : Fin n × Fin n → A ⧸ Ideal.span {D.uniformizer ^ (K + 1)} //
          ∀ j, D.uniformizer ^ (K + 1) ∣
            L.gramFlatValue (QuadFormsKB.LocalDensity.DVR.liftI D.uniformizer (K + 1) x) j -
              L.gramUpperTarget j} *
          LocalDensityMass.Hanke.DVR.q A ^ Fintype.card (GramUpperIndex n) =
        LocalDensityMass.Hanke.DVR.q A ^ Fintype.card (Fin n × Fin n) *
          Nat.card {x : Fin n × Fin n → A ⧸ Ideal.span {D.uniformizer ^ K} //
            ∀ j, D.uniformizer ^ K ∣
              L.gramFlatValue (QuadFormsKB.LocalDensity.DVR.liftI D.uniformizer K x) j -
                L.gramUpperTarget j} := by
  haveI : Finite (IsLocalRing.ResidueField A) := D.residueField_finite_of_quotientOne
  obtain ⟨a, d, had, himg⟩ := L.gramFlat_image D.uniformizer_irreducible
  refine ⟨d, fun K hK => ?_⟩
  have h := QuadFormsKB.LocalDensity.DVR.card_sol_succ D.uniformizer D.uniformizer_irreducible
    L.gramFlatValue L.gramFlatDerivative L.gramFlatValue_taylor
    L.gramUpperTarget d K hK (fun x hx c => himg K (by omega) x hx c)
  rw [LocalDensityMass.Hanke.DVR.quadFormsKB_q_eq] at h
  exact h

end BasedLattice
end LocalDensityMass
