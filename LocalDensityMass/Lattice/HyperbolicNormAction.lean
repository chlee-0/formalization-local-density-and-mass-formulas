import LocalDensityMass.Lattice.HyperbolicOnePlaneSplitting
import LocalDensityMass.Lattice.HyperbolicModelExtension
import LocalDensityMass.Geometry.Smoothening.SmoothCanonicalLatticePreservationBasic

/-! The norm tensors in the one-plane action comparison of
`lem:beta-hyperbolic-extension`. The old norm summand intertwines
the action and the added scaled plane is fixed. -/

noncomputable section

open CategoryTheory IsLocalRing
open scoped TensorProduct Matrix

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "π" => D.uniformizer

/-- The old summand in the norm lattice of the one-plane sum. -/
def hyperbolicOldNormMap (i : ℕ) :
    L.normLattice π i →ₗ[A] (M).normLattice π i :=
  ((hyperbolicOnePlaneSplitting D L s).normEquiv i).toLinearMap.comp
    (LinearMap.inl A _ _)

/-- The plane summand in the norm lattice, scaled by `π^(i-s)`. -/
def hyperbolicPlaneNormMap (i : ℕ) :
    (Fin 2 → A) →ₗ[A] (M).normLattice π i :=
  ((hyperbolicOnePlaneSplitting D L s).normEquiv i).toLinearMap.comp
    (LinearMap.inr A _ _)

variable {S : Type u} [CommRing S] [Algebra A S]

private theorem twistCoordinates_map_mul (a : S) (x : Fin n → A) (y : Fin 1 → Fin 2 → A) :
    (fun j => algebraMap A S (twistCoordinates (x, y) j) * a) =
      twistCoordinates (fun j => algebraMap A S (x j) * a,
        fun b j => algebraMap A S (y b j) * a) := by
  funext j
  have h (z : Fin n ⊕ (Fin 2 × Fin 1)) :
      algebraMap A S (Sum.elim x (fun p => y p.2 p.1) z) * a =
        Sum.elim (fun j => algebraMap A S (x j) * a)
          (fun p => algebraMap A S (y p.2 p.1) * a) z := by
    cases z <;> rfl
  exact h _

private def oldCoordinates (S : Type u) [CommRing S] :
    (Fin n → S) →ₗ[S] (Fin (n+2) → S) :=
  (twistCoordinates (k := 1)).toLinearMap.comp (LinearMap.inl S _ _)

private def planeCoordinates (S : Type u) [CommRing S] :
    (Fin 2 → S) →ₗ[S] (Fin (n+2) → S) :=
  (twistCoordinates (k := 1)).toLinearMap.comp
    ((LinearMap.inr S _ _).comp (LinearMap.pi fun _ : Fin 1 => LinearMap.id))

private theorem oldNorm_coordinates (i : ℕ) (w : S ⊗[A] L.normLattice π i) :
    (M).scalarSubmoduleMap _ ((L.hyperbolicOldNormMap D s i).baseChange S w) =
      oldCoordinates S (L.scalarSubmoduleMap _ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, (M).scalarSubmoduleMap_tmul, L.scalarSubmoduleMap_tmul]
    have hx := (hyperbolicOnePlaneSplitting D L s).normEquiv_coe i (x, 0)
    change (fun j => algebraMap A S
      (((hyperbolicOnePlaneSplitting D L s).normEquiv i (x, 0)).val j) * a) = _
    rw [hx]
    simp only [smul_zero]
    have h := twistCoordinates_map_mul (n := n) a x.val (0 : Fin 1 → Fin 2 → A)
    simp only [Pi.zero_apply, map_zero, zero_mul] at h
    exact h

private theorem planeNorm_coordinates (i : ℕ) (w : S ⊗[A] (Fin 2 → A)) :
    (M).scalarSubmoduleMap _ ((L.hyperbolicPlaneNormMap D s i).baseChange S w) =
      planeCoordinates S (algebraMap A S (π^(i-s)) •
        TensorProduct.piScalarRight A S S (Fin 2) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add w z hw hz => simp only [map_add, smul_add, hw, hz]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, (M).scalarSubmoduleMap_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    have hy := (hyperbolicOnePlaneSplitting D L s).normEquiv_coe i (0, y)
    change (fun j => algebraMap A S
      (((hyperbolicOnePlaneSplitting D L s).normEquiv i (0, y)).val j) * a) = _
    rw [hy]
    have hc (j : Fin 2) :
        algebraMap A S ((π^(i-s) • y) j) * a =
          (algebraMap A S (π^(i-s)) • fun b => y b • a) j := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]
    have h := twistCoordinates_map_mul (n := n) a (0 : Fin n → A)
      (fun _ : Fin 1 => π^(i-s) • y)
    simp only [Pi.zero_apply, map_zero, zero_mul, hc] at h
    exact h

variable [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A S]

/-- The block extension intertwines the old norm tensor action. -/
theorem hyperbolicOldNorm_action (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] L.normLattice π i) :
    (M).smoothPointNormTensorEquiv D i (L.hyperbolicNaivePoint D (fun _ : Fin 1 => s) p)
        ((L.hyperbolicOldNormMap D s i).baseChange S w) =
      (L.hyperbolicOldNormMap D s i).baseChange S
        (L.smoothPointNormTensorEquiv D i p w) := by
  letI : Module.Flat A S := Algebra.Smooth.flat A S
  apply (M).scalarSubmoduleMap_injective ((M).normLattice π i)
  rw [((M).smoothPointNormTensorEquiv_coordinates D i _ _).1,
    oldNorm_coordinates, oldNorm_coordinates,
    (L.smoothPointNormTensorEquiv_coordinates D i p w).1]
  exact hyperbolicMatrixExtension_coordinates p.matrix _ 0

/-- The block extension fixes every tensor in the scaled plane summand. -/
theorem hyperbolicPlaneNorm_action (i : ℕ) (p : NaiveOrthogonal.Point L.gram S)
    (w : S ⊗[A] (Fin 2 → A)) :
    (M).smoothPointNormTensorEquiv D i (L.hyperbolicNaivePoint D (fun _ : Fin 1 => s) p)
        ((L.hyperbolicPlaneNormMap D s i).baseChange S w) =
      (L.hyperbolicPlaneNormMap D s i).baseChange S w := by
  letI : Module.Flat A S := Algebra.Smooth.flat A S
  apply (M).scalarSubmoduleMap_injective ((M).normLattice π i)
  rw [((M).smoothPointNormTensorEquiv_coordinates D i _ _).1, planeNorm_coordinates]
  have h := hyperbolicMatrixExtension_coordinates p.matrix 0
    (fun _ : Fin 1 => algebraMap A S (π^(i-s)) • TensorProduct.piScalarRight A S S (Fin 2) w)
  rw [Matrix.mulVec_zero] at h
  exact h

/-- Both norm actions for the point obtained through the model extension. -/
theorem hyperbolicModelExtension_norm_action (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
    (x : AffineEtaleReduction.affine (A := A) S ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)
    (i : ℕ) (w : S ⊗[A] L.normLattice π i) (v : S ⊗[A] (Fin 2 → A)) :
    let p := L.stageNaivePoint D mL x
    let q := (M).stageNaivePoint D mM
      (x ≫ L.hyperbolicModelExtension D (fun _ : Fin 1 => s) mL mM hmL)
    (M).smoothPointNormTensorEquiv D i q ((L.hyperbolicOldNormMap D s i).baseChange S w) =
      (L.hyperbolicOldNormMap D s i).baseChange S (L.smoothPointNormTensorEquiv D i p w) ∧
    (M).smoothPointNormTensorEquiv D i q ((L.hyperbolicPlaneNormMap D s i).baseChange S v) =
      (L.hyperbolicPlaneNormMap D s i).baseChange S v := by
  dsimp only
  rw [L.hyperbolicModelExtension_naivePoint D (fun _ : Fin 1 => s) mL mM hmL x]
  exact ⟨L.hyperbolicOldNorm_action D s i _ w,
    L.hyperbolicPlaneNorm_action D s i _ v⟩

end LocalDensityMass.BasedLattice
