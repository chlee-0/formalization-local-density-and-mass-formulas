import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangCotangentCore

/-! Whole square-zero Frobenius rigidity and orbit lift correction.
The geometric group and coefficient Frobenius are the ones. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.OrbitInfinitesimal
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire Frobenius values are insensitive to square-zero changes of a point. -/
def ConstantOnSquareZero {k : Type u} [CommRing k] {R : Type u} [CommRing R]
    [Algebra k R] (F : R →ₐ[k] R) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C] (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (f g : R →ₐ[k] C), (Ideal.Quotient.mkₐ k I).comp f = (Ideal.Quotient.mkₐ k I).comp g →
      f.comp F = g.comp F

section Frobenius
variable (κ : Type u) [Field κ] [Fintype κ]
variable {C : Type u} [CommRing C] [Algebra κ C]

/-- Q-powers agree across an entire square-zero ideal, including zero rings. -/
theorem pow_card_eq_of_quotient (I : Ideal C) (hI : I ^ 2 = ⊥) (a b : C)
    (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) :
    a ^ Fintype.card κ = b ^ Fintype.card κ := by
  have hm : a - b ∈ I := Ideal.Quotient.eq.mp h
  have hz : (a - b) ^ Fintype.card κ = 0 :=
    Ideal.pow_eq_zero_of_mem hI (Fintype.one_lt_card : 1 < Fintype.card κ) hm
  have hp := (FiniteField.frobeniusAlgHom κ C).map_sub a b
  change (a - b) ^ Fintype.card κ = a ^ Fintype.card κ - b ^ Fintype.card κ at hp
  exact sub_eq_zero.mp (hp.symm.trans hz)

variable (R : Type u) [CommRing R] [Algebra κ R]
variable (E : Type u) [Field E] [Algebra κ E]
local instance originalRight : Algebra E (R ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra

/-- Same scalar Frobenius is rigid on whole infinitesimal points, retaining all right coefficients. -/
theorem scalarFrobenius_constantOnSquareZero :
    ConstantOnSquareZero (FiniteFieldScheme.scalarCoordinateFrobenius κ R E) := by
  intro C _ _ I hI f g h
  letI : Algebra κ C := Algebra.compHom C (algebraMap κ E)
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [AlgHom.comp_apply, map_add] at *; rw [hz, hw]
  | tmul r a =>
    have he : FiniteFieldScheme.scalarCoordinateFrobenius κ R E (r ⊗ₜ[κ] a) =
        (r ⊗ₜ[κ] (1 : E)) ^ Fintype.card κ * algebraMap E (R ⊗[κ] E) a := by
      rw [FiniteFieldScheme.scalarCoordinateFrobenius_tmul, Algebra.TensorProduct.tmul_pow, one_pow]
      change _ = ((r ^ Fintype.card κ) ⊗ₜ[κ] (1 : E)) * ((1 : R) ⊗ₜ[κ] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change f (FiniteFieldScheme.scalarCoordinateFrobenius κ R E (r ⊗ₜ[κ] a)) =
      g (FiniteFieldScheme.scalarCoordinateFrobenius κ R E (r ⊗ₜ[κ] a))
    rw [he, map_mul, map_mul, map_pow, map_pow, f.commutes, g.commutes]
    congr 1
    apply pow_card_eq_of_quotient κ I hI
    exact DFunLike.congr_fun h (r ⊗ₜ[κ] (1 : E))
end Frobenius

/-- The correction order for the noncommutative orbit. -/
theorem orbit_eq_iff {G : Type u} [Group G] (g x Fg z : G) :
    g⁻¹ * x * Fg = z ↔ g = x * Fg * z⁻¹ := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  exact eq_comm

section Group
variable {k : Type u} [CommRing k]
variable (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
variable (F : R →ₐ[k] R) (hF : ConstantOnSquareZero F)
variable (x : affine (A := k) k ⟶ affine (A := k) R)
variable {C : Type u} [CommRing C] [Algebra k C]

/-- Reduction preserves the entire orbit value, through the point group. -/
theorem orbit_reduction (I : Ideal C) (p : affine (A := k) C ⟶ affine (A := k) R) :
    (pointsMap R (Ideal.Quotient.mkₐ k I)) (p ≫ LangCotangent.orbit R F x) =
      (pointsMap R (Ideal.Quotient.mkₐ k I) p) ≫ LangCotangent.orbit R F x := by
  change affineMap (Ideal.Quotient.mkₐ k I) ≫ (p ≫ LangCotangent.orbit R F x) =
    (affineMap (Ideal.Quotient.mkₐ k I) ≫ p) ≫ LangCotangent.orbit R F x
  exact (Category.assoc _ _ _).symm

include hF in
/-- Equal entire reductions force equal Frobenius group points. -/
theorem frobenius_points_eq (I : Ideal C) (hI : I ^ 2 = ⊥)
    (p q : affine (A := k) C ⟶ affine (A := k) R)
    (h : pointsMap R (Ideal.Quotient.mkₐ k I) p = pointsMap R (Ideal.Quotient.mkₐ k I) q) :
    p ≫ affineMap F = q ≫ affineMap F := by
  apply (coordinatesEquiv R).injective
  change coordinates R (p ≫ affineMap F) = coordinates R (q ≫ affineMap F)
  rw [← affineMap_coordinates R p, ← affineMap_coordinates R q, ← affineMap_comp,
    ← affineMap_comp, coordinates_affineMap, coordinates_affineMap]
  apply hF C I hI
  have hh := congrArg (coordinates R) h
  change coordinates R (affineMap (Ideal.Quotient.mkₐ k I) ≫ p) =
    coordinates R (affineMap (Ideal.Quotient.mkₐ k I) ≫ q) at hh
  simpa only [coordinates_comp] using hh

/-- Inverse/product correction constructed from an arbitrary lift. -/
def correction (p z : affine (A := k) C ⟶ affine (A := k) R) :
    affine (A := k) C ⟶ affine (A := k) R :=
  (affineMap (Algebra.ofId k C) ≫ x) * (p ≫ affineMap F) * z⁻¹

omit [GrpObj (affine (A := k) R)] in
/-- Structure maps give constant parameters on every affine scheme test. -/
theorem point_constant (p : affine (A := k) C ⟶ affine (A := k) R) :
    p ≫ LangCotangent.constantPoint R x = affineMap (Algebra.ofId k C) ≫ x := by
  rw [LangCotangent.constantPoint, ← Category.assoc]
  congr 1
  rw [← affineMap_coordinates R p, ← affineMap_comp]
  congr 1
  ext

/-- The correction retains the entire given reduction. -/
theorem correction_reduction (I : Ideal C)
    (p z : affine (A := k) C ⟶ affine (A := k) R)
    (h : (pointsMap R (Ideal.Quotient.mkₐ k I) p) ≫ LangCotangent.orbit R F x =
      pointsMap R (Ideal.Quotient.mkₐ k I) z) :
    pointsMap R (Ideal.Quotient.mkₐ k I) (correction R F x p z) =
      pointsMap R (Ideal.Quotient.mkₐ k I) p := by
  rw [LangCotangent.orbit_points, point_constant] at h
  have hx : (pointsMap R (Ideal.Quotient.mkₐ k I)) (affineMap (Algebra.ofId k C) ≫ x) =
      affineMap (Algebra.ofId k (C ⧸ I)) ≫ x := by
    change affineMap (Ideal.Quotient.mkₐ k I) ≫ (affineMap (Algebra.ofId k C) ≫ x) = _
    rw [← Category.assoc, ← affineMap_comp]
    congr 1
  have hf : (pointsMap R (Ideal.Quotient.mkₐ k I)) (p ≫ affineMap F) =
      (pointsMap R (Ideal.Quotient.mkₐ k I) p) ≫ affineMap F := by
    change affineMap (Ideal.Quotient.mkₐ k I) ≫ (p ≫ affineMap F) = _
    exact (Category.assoc _ _ _).symm
  rw [correction, map_mul, map_mul, map_inv, hx, hf]
  exact ((orbit_eq_iff _ _ _ _).mp h).symm

include hF in
/-- The corrected lift has exactly the requested whole orbit value. -/
theorem correction_orbit (I : Ideal C) (hI : I ^ 2 = ⊥)
    (p z : affine (A := k) C ⟶ affine (A := k) R)
    (h : (pointsMap R (Ideal.Quotient.mkₐ k I) p) ≫ LangCotangent.orbit R F x =
      pointsMap R (Ideal.Quotient.mkₐ k I) z) :
    correction R F x p z ≫ LangCotangent.orbit R F x = z := by
  rw [LangCotangent.orbit_points]
  apply (orbit_eq_iff _ _ _ _).mpr
  rw [frobenius_points_eq R F hF I hI _ p (correction_reduction R F x I p z h)]
  rw [point_constant]
  rfl

include hF in
/-- A fixed entire reduction and orbit value determine a unique lift. -/
theorem orbit_unique (I : Ideal C) (hI : I ^ 2 = ⊥)
    (p q : affine (A := k) C ⟶ affine (A := k) R)
    (h : pointsMap R (Ideal.Quotient.mkₐ k I) p = pointsMap R (Ideal.Quotient.mkₐ k I) q)
    (ho : p ≫ LangCotangent.orbit R F x = q ≫ LangCotangent.orbit R F x) : p = q := by
  have hf := frobenius_points_eq R F hF I hI p q h
  rw [LangCotangent.orbit_points, LangCotangent.orbit_points, point_constant, point_constant, hf] at ho
  exact inv_injective (mul_right_cancel (mul_right_cancel ho))

include hF in
/-- Smoothness supplies an arbitrary lift. The correction supplies its entire orbit equation. -/
theorem exists_orbit_lift [Algebra.FormallySmooth k R] (I : Ideal C) (hI : I ^ 2 = ⊥)
    (p : R →ₐ[k] C ⧸ I) (z : R →ₐ[k] C)
    (hp : p.comp (coordinates R (LangCotangent.orbit R F x)) = (Ideal.Quotient.mkₐ k I).comp z) :
    ∃ q : R →ₐ[k] C, (Ideal.Quotient.mkₐ k I).comp q = p ∧
      q.comp (coordinates R (LangCotangent.orbit R F x)) = z := by
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k R I hI p
  have h : (pointsMap R (Ideal.Quotient.mkₐ k I) (affineMap g)) ≫ LangCotangent.orbit R F x =
      pointsMap R (Ideal.Quotient.mkₐ k I) (affineMap z) := by
    change (affineMap (Ideal.Quotient.mkₐ k I) ≫ affineMap g) ≫ _ =
      affineMap (Ideal.Quotient.mkₐ k I) ≫ affineMap z
    rw [← affineMap_comp, hg, ← affineMap_coordinates R (LangCotangent.orbit R F x),
      ← affineMap_comp, ← affineMap_comp, hp]
  let c := correction R F x (affineMap g) (affineMap z)
  refine ⟨coordinates R c, ?_, ?_⟩
  · have hc := congrArg (coordinates R) (correction_reduction R F x I (affineMap g) (affineMap z) h)
    change coordinates R (affineMap (Ideal.Quotient.mkₐ k I) ≫ c) = _ at hc
    change coordinates R (affineMap (Ideal.Quotient.mkₐ k I) ≫ c) =
      coordinates R (affineMap (Ideal.Quotient.mkₐ k I) ≫ affineMap g) at hc
    rw [coordinates_comp, coordinates_comp, coordinates_affineMap, hg] at hc
    exact hc
  · have hc := correction_orbit R F hF x I hI (affineMap g) (affineMap z) h
    have he := congrArg (coordinates R) hc
    change coordinates R (c ≫ LangCotangent.orbit R F x) = coordinates R (affineMap z) at he
    rw [← affineMap_coordinates R c, coordinates_comp, coordinates_affineMap] at he
    exact he

include hF in
/-- The entire orbit coordinate equations and reductions determine a unique algebra lift. -/
theorem orbit_lift_unique (I : Ideal C) (hI : I ^ 2 = ⊥) (p q : R →ₐ[k] C)
    (h : (Ideal.Quotient.mkₐ k I).comp p = (Ideal.Quotient.mkₐ k I).comp q)
    (ho : p.comp (coordinates R (LangCotangent.orbit R F x)) =
      q.comp (coordinates R (LangCotangent.orbit R F x))) : p = q := by
  have hp : affineMap p = affineMap q := by
    apply orbit_unique R F hF x I hI
    · change affineMap (Ideal.Quotient.mkₐ k I) ≫ affineMap p =
        affineMap (Ideal.Quotient.mkₐ k I) ≫ affineMap q
      rw [← affineMap_comp, ← affineMap_comp, h]
    · rw [← affineMap_coordinates R (LangCotangent.orbit R F x),
        ← affineMap_comp, ← affineMap_comp, ho]
  exact (coordinates_affineMap R p).symm.trans ((congrArg (coordinates R) hp).trans (coordinates_affineMap R q))
end Group
end LocalDensityMass.OrbitInfinitesimal
