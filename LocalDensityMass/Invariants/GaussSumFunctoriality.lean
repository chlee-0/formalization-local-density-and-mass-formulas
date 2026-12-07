import LocalDensityMass.Invariants.GaussBinarySign
import LocalDensityMass.Geometry.Components.OddComponents.AuxiliaryPlaneTwist
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The normalized quadratic Gauss sum is invariant under integral isometries and
multiplicative on orthogonal sums, including empty sums and repeated scales.
The finite quotient can be an arbitrary finite ring. See `prop:beta-all-relations`. -/
noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)
local notation:max "R" m:arg => CongruenceRing D.uniformizer m
local notation:max "mk" m:arg => Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ m})

private theorem twistCoordinates_mk (m : ℕ)
    (x : Fin n → A) (z : Fin k → Fin 2 → A) :
    (fun i => mk m (twistCoordinates (x,z) i)) =
      twistCoordinates (A := R m) (fun i => mk m (x i), fun a i => mk m (z a i)) := by
  funext i
  change mk m (Sum.elim x (fun p => z p.2 p.1)
      (((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans
        finSumFinEquiv).symm i)) =
    Sum.elim (fun a => mk m (x a)) (fun p => mk m (z p.2 p.1))
      (((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans
        finSumFinEquiv).symm i)
  cases h : (((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans
    finSumFinEquiv).symm i) <;> rfl

private theorem hyperbolic_Q_split (x : Fin n → A) (z : Fin k → Fin 2 → A) :
    (multiHyperbolicSum D L t).Q (twistCoordinates (x,z)) =
      L.Q x + ∑ a, (hyperbolicPlane (F := F) D (t a)).Q (z a) := by
  change (multiHyperbolicSum D L t).h (twistCoordinates (x,z))
    (twistCoordinates (x,z)) = _
  rw [multiHyperbolicSum_pairing]
  change L.Q x + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [hyperbolicPlane_Q]
  ring

private theorem twisted_Q_split (τ : A) (x : Fin n → A) (z : Fin k → Fin 2 → A) :
    (multiTwistedSum D L t τ).Q (twistCoordinates (x,z)) =
      L.Q x + ∑ a, (twistedPlane (F := F) D (t a) τ).Q (z a) := by
  change (multiTwistedSum D L t τ).h (twistCoordinates (x,z))
    (twistCoordinates (x,z)) = _
  rw [multiTwistedSum_pairing]
  change L.Q x + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [twistedPlane_Q]
  ring

/-- Reduction of a quadratic splitting uses representatives only inside the proof. -/
private theorem level_split (S : BasedLattice A F (n+2*k))
    (B : Fin k → BasedLattice A F 2)
    (hQ : ∀ x z, S.Q (twistCoordinates (x,z)) = L.Q x + ∑ a, (B a).Q (z a))
    (m : ℕ) (x : Fin n → R m) (z : Fin k → Fin 2 → R m) :
    S.levelQuadratic D m (twistCoordinates (x,z)) =
      L.levelQuadratic D m x + ∑ a, (B a).levelQuadratic D m (z a) := by
  classical
  choose x' hx using fun i => Ideal.Quotient.mk_surjective (x i)
  choose z' hz using fun a i => Ideal.Quotient.mk_surjective (z a i)
  have hx' : x = fun i => mk m (x' i) := by funext i; exact (hx i).symm
  have hz' : z = fun a i => mk m (z' a i) := by funext a i; exact (hz a i).symm
  rw [hx', hz', ← twistCoordinates_mk D m, S.levelQuadratic_mk D m,
    L.levelQuadratic_mk D m, hQ]
  simp only [map_add, map_sum, levelQuadratic_mk]

private theorem character_sum {C I : Type*} [AddCommMonoid C] (χ : AddChar C ℂ)
    (s : Finset I) (f : I → C) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, χ.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, χ.map_add_eq_mul, ih]

/-- The normalization splits by the same coordinate equivalence as the sum. -/
private theorem average_split (S : BasedLattice A F (n+2*k))
    (B : Fin k → BasedLattice A F 2) (m : ℕ) (χ : AddChar (R m) ℂ)
    (hQ : ∀ x z, S.levelQuadratic D m (twistCoordinates (x,z)) =
      L.levelQuadratic D m x + ∑ a, (B a).levelQuadratic D m (z a)) :
    S.gaussSum D m χ = L.gaussSum D m χ * ∏ a, (B a).gaussSum D m χ := by
  classical
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  let E := (twistCoordinates (A := R m) (n := n) (k := k)).toEquiv
  have hsum : (∑ y, χ (S.levelQuadratic D m y)) =
      (∑ x, χ (L.levelQuadratic D m x)) *
        ∏ a, ∑ z, χ ((B a).levelQuadratic D m z) := by
    calc
      _ = ∑ p : (Fin n → R m) × (Fin k → Fin 2 → R m),
          χ (S.levelQuadratic D m (E p)) :=
        (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
      _ = _ := by
        change (∑ p : (Fin n → R m) × (Fin k → Fin 2 → R m),
          χ (S.levelQuadratic D m (twistCoordinates p))) = _
        rw [Fintype.sum_prod_type]
        simp_rw [hQ, χ.map_add_eq_mul, character_sum, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (a : Fin k) (z : Fin 2 → R m) =>
          χ ((B a).levelQuadratic D m z)), ← Finset.sum_mul]
  have hcard : (Nat.card (Fin (n+2*k) → R m) : ℂ) =
      (Nat.card (Fin n → R m) : ℂ) *
        ∏ _a : Fin k, (Nat.card (Fin 2 → R m) : ℂ) := by
    have hc := congrArg (fun c : ℕ => (c : ℂ)) (Nat.card_congr E).symm
    simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul,
      Nat.cast_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hc
  change (Nat.card (Fin (n+2*k) → R m) : ℂ)⁻¹ *
      (∑ y, χ (S.levelQuadratic D m y)) =
    ((Nat.card (Fin n → R m) : ℂ)⁻¹ * ∑ x, χ (L.levelQuadratic D m x)) *
      ∏ a, ((Nat.card (Fin 2 → R m) : ℂ)⁻¹ * ∑ z, χ ((B a).levelQuadratic D m z))
  rw [hcard, hsum, mul_inv_rev, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  ring

/-- Multiplicativity for both finite families of auxiliary planes. -/
theorem gaussSum_orthogonalSum (m : ℕ)
    (χ : AddChar (CongruenceRing D.uniformizer m) ℂ) (τ : A) :
    (multiHyperbolicSum D L t).gaussSum D m χ =
        L.gaussSum D m χ *
          (∏ a : Fin k, (hyperbolicPlane (F := F) D (t a)).gaussSum D m χ) ∧
    (multiTwistedSum D L t τ).gaussSum D m χ =
        L.gaussSum D m χ *
          (∏ a : Fin k, (twistedPlane (F := F) D (t a) τ).gaussSum D m χ) := by
  constructor
  · apply average_split D L
    exact level_split D L _ _ (hyperbolic_Q_split D L t) m
  · apply average_split D L
    exact level_split D L _ _ (twisted_Q_split D L t τ) m

/-- A unit Gram congruence preserves the normalized finite sum at every level. -/
theorem gaussSum_of_integralIsometry {d : ℕ} (M N : BasedLattice A F d)
    (P : Matrix (Fin d) (Fin d) A) (hP : IsUnit P)
    (hGram : Pᵀ * M.gram * P = N.gram) (m : ℕ)
    (χ : AddChar (CongruenceRing D.uniformizer m) ℂ) :
    M.gaussSum D m χ = N.gaussSum D m χ := by
  classical
  letI : Finite (R m) := D.quotient_finite m
  letI : Fintype (R m) := Fintype.ofFinite (R m)
  let Pbar : Matrix (Fin d) (Fin d) (R m) := P.map (mk m)
  have hunit : IsUnit Pbar := hP.map (mk m).mapMatrix
  have hsurj : Function.Surjective (fun x => Pbar *ᵥ x) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  let E : (Fin d → R m) ≃ (Fin d → R m) :=
    Equiv.ofBijective (fun x => Pbar *ᵥ x) (Finite.surjective_iff_bijective.mp hsurj)
  have hg : Pbarᵀ * M.gram.map (mk m) * Pbar = N.gram.map (mk m) := by
    simpa only [Pbar, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (fun G => G.map (mk m)) hGram
  have hQ (z : Fin d → R m) : M.levelQuadratic D m (E z) = N.levelQuadratic D m z := by
    change (M.gram.map (mk m)).toBilin' (Pbar *ᵥ z) (Pbar *ᵥ z) =
      (N.gram.map (mk m)).toBilin' z z
    simp only [Matrix.toBilin'_apply']
    calc
      _ = ((M.gram.map (mk m)) *ᵥ (Pbar *ᵥ z)) ⬝ᵥ (Pbar *ᵥ z) :=
        dotProduct_comm _ _
      _ = z ⬝ᵥ Pbarᵀ *ᵥ ((M.gram.map (mk m)) *ᵥ (Pbar *ᵥ z)) :=
        (Matrix.dotProduct_transpose_mulVec Pbar z _).symm
      _ = z ⬝ᵥ (Pbarᵀ * M.gram.map (mk m) * Pbar) *ᵥ z := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by rw [hg]
  have hsum : (∑ x, χ (M.levelQuadratic D m x)) = ∑ x, χ (N.levelQuadratic D m x) := by
    exact (Fintype.sum_equiv E (fun z => χ (N.levelQuadratic D m z))
      (fun z => χ (M.levelQuadratic D m z))
      (fun z => (congrArg χ (hQ z)).symm)).symm
  change (Nat.card (Fin d → R m) : ℂ)⁻¹ * (∑ x, χ (M.levelQuadratic D m x)) =
    (Nat.card (Fin d → R m) : ℂ)⁻¹ * ∑ x, χ (N.levelQuadratic D m x)
  rw [hsum]

end LocalDensityMass.BasedLattice
