import LocalDensityMass.Foundations.CotangentTheory.AffineInvariantDifferential
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic
import LocalDensityMass.Geometry.Smoothening.GenericCotangentRank

/-! The same integral universal matrix and its inverse in the
invariant differential frame. No Lie-lattice or local-DVR certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- Point coordinates evaluate the same universal forward array. -/
theorem integralMatrix_point_coordinates
    {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (i j : Fin n) :
    letI := NaiveOrthogonal.groupObject L.gram
    coordinates (L.geometricDilatationStage D m).carrier x
      ((L.universalPoint D m).matrix i j) =
      (NaiveOrthogonal.affinePointsMulEquiv L.gram T
        (x ≫ L.geometricDilatationSourceComparisonOver D m)).matrix i j := by
  letI := NaiveOrthogonal.groupObject L.gram
  let B := (L.geometricDilatationStage D m).carrier
  let c := L.geometricDilatationSourceCoordinateMap D m
  have hc : NaiveOrthogonal.affinePoint L.gram ((coordinates B x).comp c) =
      x ≫ L.geometricDilatationSourceComparisonOver D m := by
    change affineMap ((coordinates B x).comp c) = x ≫ affineMap c
    rw [affineMap_comp, affineMap_coordinates]
  have hpoint := NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram
    ((coordinates B x).comp c)
  have hnat := NaiveOrthogonal.represented_natural L.gram (coordinates B x) c
  exact (congrArg (fun p : NaiveOrthogonal.Point L.gram T => p.matrix i j) hnat).symm.trans
    ((congrArg (fun p : NaiveOrthogonal.Point L.gram T => p.matrix i j) hpoint.symm).trans
      (congrArg (fun z => (NaiveOrthogonal.affinePointsMulEquiv L.gram T z).matrix i j) hc))

/-- The product gives the whole matrix coefficient law. -/
theorem integralMatrix_product_coordinates
    {T : Type u} [CommRing T] [Algebra A T]
    (x y : affine (A := A) T ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (i j : Fin n) :
    letI := (L.geometricDilatationStage D m).group
    coordinates (L.geometricDilatationStage D m).carrier (x * y)
      ((L.universalPoint D m).matrix i j) =
      ∑ k, coordinates (L.geometricDilatationStage D m).carrier x
        ((L.universalPoint D m).matrix i k) *
        coordinates (L.geometricDilatationStage D m).carrier y
          ((L.universalPoint D m).matrix k j) := by
  letI := (L.geometricDilatationStage D m).group
  letI := NaiveOrthogonal.groupObject L.gram
  letI := L.geometricDilatationSourceComparison_isMonHom D m
  let c := L.geometricDilatationSourceComparisonOver D m
  let E := NaiveOrthogonal.affinePointsMulEquiv L.gram T
  have hm : E ((x * y) ≫ c) = E (x ≫ c) * E (y ≫ c) :=
    (congrArg E (MonObj.mul_comp x y c)).trans (E.map_mul _ _)
  have hmat := congrArg (fun p : NaiveOrthogonal.Point L.gram T => p.matrix i j) hm
  refine (L.integralMatrix_point_coordinates D m (x * y) i j).trans (hmat.trans ?_)
  change (∑ k, (E (x ≫ c)).matrix i k * (E (y ≫ c)).matrix k j) = _
  exact Finset.sum_congr rfl (fun k _ =>
    congrArg₂ (· * ·) (L.integralMatrix_point_coordinates D m x i k).symm
      (L.integralMatrix_point_coordinates D m y k j).symm)

/-- Universal left translation of every matrix coefficient. -/
theorem integralMatrix_leftTranslation (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    translation B (𝟙 (affine (A := A) B))
      ((1 : B) ⊗ₜ[A] (L.universalPoint D m).matrix i j) =
      ∑ k, (L.universalPoint D m).matrix i k ⊗ₜ[A]
        (L.universalPoint D m).matrix k j := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  let g : Fin n → Fin n → B := (L.universalPoint D m).matrix
  change translation B (𝟙 (affine (A := A) B)) ((1 : B) ⊗ₜ[A] g i j) =
    ∑ k, g i k ⊗ₜ[A] g k j
  have hp := L.integralMatrix_product_coordinates D m
    (affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) ≫
      𝟙 (affine (A := A) B))
    (affineMap (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)) i j
  have ht := translation_tmul B (𝟙 (affine (A := A) B)) (1 : B) (g i j)
  change _ = ∑ k, _ at hp
  have hv : translation B (𝟙 (affine (A := A) B)) ((1 : B) ⊗ₜ[A] g i j) =
      coordinates B ((affineMap (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) ≫
        𝟙 (affine (A := A) B)) *
        affineMap (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)) (g i j) := by
    exact ht.trans (by rw [← Algebra.TensorProduct.one_def, one_mul])
  refine hv.trans (hp.trans ?_)
  simp only [Category.comp_id, coordinates_affineMap,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- Invariant frame sends du to u times its identity differential. -/
theorem integralMatrix_invariantDifferential (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    invariantDifferentialEquiv B
      (KaehlerDifferential.D A B ((L.universalPoint D m).matrix i j)) =
      ∑ k, (L.universalPoint D m).matrix i k ⊗ₜ[A]
        IdentityDifferential.d B (counit (A := A) B)
          ((L.universalPoint D m).matrix k j) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  let g : Fin n → Fin n → B := (L.universalPoint D m).matrix
  change invariantDifferentialEquiv B (KaehlerDifferential.D A B (g i j)) =
    ∑ k, g i k ⊗ₜ[A] IdentityDifferential.d B (counit (A := A) B) (g k j)
  exact (invariantDifferentialEquiv_D B (g i j)).trans
    ((congrArg (IdentityDifferential.tensorD B (counit (A := A) B) B)
      (L.integralMatrix_leftTranslation D m i j)).trans (by
        simp only [map_sum, IdentityDifferential.tensorD_tmul]
        rfl))

/-- The inverse frame is the whole u inverse du,using the stored inverse. -/
theorem integralMatrix_logarithmicDifferential (i j : Fin n) :
    let B := (L.geometricDilatationStage D m).carrier
    letI := (L.geometricDilatationStage D m).group
    (invariantDifferentialEquiv B).symm
      ((1 : B) ⊗ₜ[A] IdentityDifferential.d B (counit (A := A) B)
        ((L.universalPoint D m).matrix i j)) =
      ∑ k, (L.universalPoint D m).inverse i k •
        KaehlerDifferential.D A B ((L.universalPoint D m).matrix k j) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI := (L.geometricDilatationStage D m).group
  let u := L.universalPoint D m
  let g : Fin n → Fin n → B := u.matrix
  let v : Fin n → Fin n → B := u.inverse
  change (invariantDifferentialEquiv B).symm
    ((1 : B) ⊗ₜ[A] IdentityDifferential.d B (counit (A := A) B) (g i j)) =
    ∑ k, v i k • KaehlerDifferential.D A B (g k j)
  have hf (k : Fin n) : invariantDifferentialEquiv B
      (KaehlerDifferential.D A B (g k j)) =
      ∑ l, g k l ⊗ₜ[A] IdentityDifferential.d B (counit (A := A) B) (g l j) :=
    L.integralMatrix_invariantDifferential D m k j
  apply (invariantDifferentialEquiv B).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  simp only [map_smul, hf, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← TensorProduct.sum_tmul]
  have h (l : Fin n) : ∑ k, v i k * g k l = (if i = l then (1 : B) else 0) :=
    (congrArg (fun M : Matrix (Fin n) (Fin n) B => M i l) u.inverse_mul).trans (by rfl)
  simp_rw [h]
  first
  | rfl
  | change (1 : B) ⊗ₜ[A] IdentityDifferential.d B (counit (A := A) B) (g i j) =
      ∑ l, (if i = l then (1 : B) else 0) ⊗ₜ[A]
        IdentityDifferential.d B (counit (A := A) B) (g l j)
    symm
    calc
      _ = (if i = i then (1 : B) else 0) ⊗ₜ[A]
          IdentityDifferential.d B (counit (A := A) B) (g i j) := by
        apply Finset.sum_eq_single i
        · intro l _ hli
          rw [if_neg (Ne.symm hli), TensorProduct.zero_tmul]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = _ := by rw [if_pos rfl]
end LocalDensityMass.BasedLattice
