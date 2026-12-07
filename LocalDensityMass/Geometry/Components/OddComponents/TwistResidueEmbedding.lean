import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueFrobenius
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic

/-! Embedding the residue ring B ⊗[A] κ into an algebraic closure of κ
in `lem:auxiliary-plane-twist`.

With Tr_{κ/F_2}(τ̄) = 1 the `SourceTwistResidueFrobenius` shows that σ_κ is the q-Frobenius on
B ⊗[A] κ and that every nonzero element is a unit. Let κ̄ = AlgebraicClosure κ and q = card κ.
* θ̄ is a root of X^2 + X − τ in κ̄ (`thetaClosure`), and θ ↦ θ̄, c ↦ c defines an A-algebra map
 B ⊗[A] κ → κ̄ (`residueEmbedding`) that restricts to algebraMap on κ.
* It is injective (`residueEmbedding_injective`) and intertwines σ_κ with x ↦ x^q
 (`residueEmbedding_sigma`); every image is fixed by x ↦ x^(q^2) (`residueEmbedding_pow_sq`).
* B ⊗[A] κ ≃ κ × κ through the coordinates (`residueEquivProd`), so it has q^2 elements.
* Hence the image is exactly {x ∈ κ̄ | x^(q^2) = x} (`mem_range_residueEmbedding`): the image has q^2
 elements and lies among the at most q^2 roots of X^(q^2) − X.
Source instance: κ is an A-algebra through the same residue map D.reduction
(`twistResidueEmbedding`). -/
noncomputable section
open scoped TensorProduct
open Polynomial
universe u
namespace LocalDensityMass.BasedLattice

section Residue
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (τ : A)
  (κ : Type u) [Field κ] [Fintype κ] [CharP κ 2] [Algebra A κ]

local instance : Algebra (ZMod 2) κ := ZMod.algebra κ 2

theorem twistCoords_theta : twistCoords τ (theta τ) = (0, 1) :=
  twistCoords_eq τ (by simp only [map_zero, map_one, zero_add, one_mul])

theorem twistPolynomial_map_degree :
    ((twistPolynomial τ).map (algebraMap A (AlgebraicClosure κ))).degree ≠ 0 := by
  rw [(twistPolynomial_monic τ).degree_map,
    Polynomial.degree_eq_natDegree (twistPolynomial_monic τ).ne_zero, twistPolynomial_natDegree]
  simp

/-- A root θ̄ of X^2 + X − τ in the algebraic closure of κ. -/
def thetaClosure : AlgebraicClosure κ :=
  Classical.choose (IsAlgClosed.exists_root _ (twistPolynomial_map_degree τ κ))

theorem thetaClosure_spec :
    (twistPolynomial τ).eval₂ (algebraMap A (AlgebraicClosure κ)) (thetaClosure τ κ) = 0 := by
  rw [← Polynomial.eval_map]
  exact Classical.choose_spec (IsAlgClosed.exists_root _ (twistPolynomial_map_degree τ κ))

/-- The A-algebra map B ⊗[A] κ → κ̄, θ ↦ θ̄, c ↦ c. -/
def residueEmbedding : TwistRing τ ⊗[A] κ →ₐ[A] AlgebraicClosure κ :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.liftAlgHom (twistPolynomial τ) (Algebra.ofId A (AlgebraicClosure κ))
      (thetaClosure τ κ) (thetaClosure_spec τ κ))
    (IsScalarTower.toAlgHom A κ (AlgebraicClosure κ)) (fun _ _ => Commute.all _ _)

theorem residueEmbedding_includeRight (c : κ) :
    residueEmbedding τ κ (Algebra.TensorProduct.includeRight c) =
      algebraMap κ (AlgebraicClosure κ) c := by
  rw [Algebra.TensorProduct.includeRight_apply, residueEmbedding, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul]
  all_goals rfl

theorem residueEmbedding_theta :
    residueEmbedding τ κ (thetaResidue τ κ) = thetaClosure τ κ := by
  rw [thetaResidue, residueEmbedding, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- **Injective.** With Tr(τ̄) = 1 the embedding is injective. -/
theorem residueEmbedding_injective (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1) :
    Function.Injective (residueEmbedding τ κ) := by
  intro x y h
  by_contra hne
  have hu := (twistResidue_isUnit τ κ hτ (x - y) (sub_ne_zero.mpr hne)).map (residueEmbedding τ κ)
  rw [map_sub, h, sub_self] at hu
  exact not_isUnit_zero hu

/-- The embedding intertwines σ_κ with the q-power map. -/
theorem residueEmbedding_sigma (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (z : TwistRing τ ⊗[A] κ) :
    residueEmbedding τ κ (twistSigmaT τ κ z) = residueEmbedding τ κ z ^ Fintype.card κ := by
  rw [twistSigmaT_eq_pow_card τ κ hτ, map_pow]

theorem twistSigmaT_involutive (z : TwistRing τ ⊗[A] κ) : twistSigmaT τ κ (twistSigmaT τ κ z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b t =>
    rw [twistSigmaT, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      twistSigma_twistSigma, AlgHom.id_apply, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Every image is fixed by x ↦ x^(q^2). -/
theorem residueEmbedding_pow_sq (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (z : TwistRing τ ⊗[A] κ) :
    residueEmbedding τ κ z ^ (Fintype.card κ ^ 2) = residueEmbedding τ κ z := by
  calc residueEmbedding τ κ z ^ (Fintype.card κ ^ 2)
      = residueEmbedding τ κ (z ^ (Fintype.card κ ^ 2)) := (map_pow _ _ _).symm
    _ = residueEmbedding τ κ (twistSigmaT τ κ (twistSigmaT τ κ z)) := by
        rw [twistSigmaT_eq_pow_card τ κ hτ, twistSigmaT_eq_pow_card τ κ hτ, ← pow_mul, sq]
    _ = residueEmbedding τ κ z := by rw [twistSigmaT_involutive]

/-- B ⊗[A] κ ≃ κ × κ through the coordinates. -/
def residueEquivProd : TwistRing τ ⊗[A] κ ≃ κ × κ where
  toFun z := (twistCoordCT τ κ z, twistCoordDT τ κ z)
  invFun p := Algebra.TensorProduct.includeRight p.1 +
    Algebra.TensorProduct.includeRight p.2 * thetaResidue τ κ
  left_inv z := residue_decomp τ κ z
  right_inv p := by
    obtain ⟨c, d⟩ := p
    have hm : (Algebra.TensorProduct.includeRight d : TwistRing τ ⊗[A] κ) * thetaResidue τ κ =
        theta τ ⊗ₜ[A] d := by
      rw [Algebra.TensorProduct.includeRight_apply, thetaResidue, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
    change (twistCoordCT τ κ (Algebra.TensorProduct.includeRight c +
        Algebra.TensorProduct.includeRight d * thetaResidue τ κ),
      twistCoordDT τ κ (Algebra.TensorProduct.includeRight c +
        Algebra.TensorProduct.includeRight d * thetaResidue τ κ)) = (c, d)
    rw [hm]
    simp only [map_add, Algebra.TensorProduct.includeRight_apply, twistCoordCT_tmul,
      twistCoordDT_tmul, twistCoords_one, twistCoords_theta, one_smul, zero_smul, add_zero,
      zero_add]

/-- The finite type structure on B ⊗[A] κ transported from κ × κ. -/
def residueFintype : Fintype (TwistRing τ ⊗[A] κ) :=
  Fintype.ofEquiv (κ × κ) (residueEquivProd τ κ).symm

theorem residue_card :
    letI := residueFintype τ κ
    Fintype.card (TwistRing τ ⊗[A] κ) = Fintype.card κ ^ 2 := by
  letI := residueFintype τ κ
  rw [Fintype.card_congr (residueEquivProd τ κ), Fintype.card_prod, sq]

/-- **Image.** With Tr(τ̄) = 1, the image of B ⊗[A] κ in κ̄ is exactly {x | x^(q^2) = x}. -/
theorem mem_range_residueEmbedding (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (x : AlgebraicClosure κ) (hx : x ^ (Fintype.card κ ^ 2) = x) :
    ∃ z, residueEmbedding τ κ z = x := by
  classical
  letI := residueFintype τ κ
  have hq : 1 < Fintype.card κ := Fintype.one_lt_card
  set p : (AlgebraicClosure κ)[X] := X ^ Fintype.card κ ^ 2 - X with hpdef
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ two_ne_zero hq
  have hpd : p.natDegree = Fintype.card κ ^ 2 :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ two_ne_zero hq
  have hroot : ∀ y : AlgebraicClosure κ, y ^ (Fintype.card κ ^ 2) = y → y ∈ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hpdef,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hy, sub_self]
  let S : Finset (AlgebraicClosure κ) := Finset.univ.image (residueEmbedding τ κ)
  have hS : S ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    exact hroot _ (residueEmbedding_pow_sq τ κ hτ z)
  have hcardS : S.card = Fintype.card κ ^ 2 := by
    rw [Finset.card_image_of_injective _ (residueEmbedding_injective τ κ hτ), Finset.card_univ,
      residue_card τ κ]
  have hcardR : p.roots.toFinset.card ≤ Fintype.card κ ^ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hpd.le)
  have heq : S = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS (by rw [hcardS]; exact hcardR)
  have hxr := hroot x hx
  rw [← heq] at hxr
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hxr
  exact ⟨z, hz⟩

end Residue

section Source
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) (τ : A)

local instance : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- With κ an A-algebra through the same residue map D.reduction and Tr(τ̄) = 1, B ⊗[A] κ embeds into
the algebraic closure of κ over κ, intertwining σ_κ with the q-power map, with image exactly
{x | x^(q^2) = x}. -/
theorem twistResidueEmbedding (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    ∃ e : TwistRing τ ⊗[A] κ →ₐ[A] AlgebraicClosure κ,
      Function.Injective e ∧
      (∀ c : κ, e (Algebra.TensorProduct.includeRight c) = algebraMap κ (AlgebraicClosure κ) c) ∧
      (∀ z, e (twistSigmaT τ κ z) = e z ^ Fintype.card κ) ∧
      (∀ x : AlgebraicClosure κ, x ^ (Fintype.card κ ^ 2) = x → ∃ z, e z = x) := by
  letI := D.reduction.toAlgebra
  exact ⟨residueEmbedding τ κ, residueEmbedding_injective τ κ hτ,
    residueEmbedding_includeRight τ κ, residueEmbedding_sigma τ κ hτ,
    mem_range_residueEmbedding τ κ hτ⟩

end Source

end LocalDensityMass.BasedLattice
