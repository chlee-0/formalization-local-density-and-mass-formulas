import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualPairDerivative
import LocalDensityMass.Geometry.Residual.ResidualIdentityDerivation
import LocalDensityMass.Geometry.Residual.ResidualScalarRadical
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticSymmetrySpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Independence and dimension of the component tangents. -/
noncomputable section
open Module IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [Field K] [Algebra κ K]
  [PerfectField K] [Infinite K] [IsAdicComplete (maximalIdeal A) A]

include hi in
/-- A basis of the reduced factor is realized by source derivations,
with every other natural component whole zero. Empty rank0/1 pair indices remain. -/
theorem residualComponentTangent_basis (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eG := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    ∃ B : Basis {p : Fin (L.residualDimension D i) × Fin (L.residualDimension D i) // p.1 < p.2}
        K (Derivation κ (L.residualReducedQuadraticRing D i) K),
      ∀ p, ∃ d : Derivation κ (L.componentResidueRing D m) K,
        L.residualProductComponentDerivationMap D m hm i K d = B p ∧
        ∀ j : ℕ, i ≠ j →
        letI := L.residualModule D j
        letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j)) :=
          L.residualReducedQuadraticGroup D j
        let eJ := (Algebra.ofId κ K).comp
          (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D j))
        letI : Algebra (L.residualReducedQuadraticRing D j) K := eJ.toAlgebra
        L.residualProductComponentDerivationMap D m hm j K d = 0 := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eH := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residual_finiteDimensional D i
  let V := K ⊗[κ] L.Residual D i
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  let r := L.residualDimension D i
  let P := {p : Fin r × Fin r // p.1 < p.2}
  let b0 : Basis (Fin r) K V := (L.residualQuadraticBasis D i).baseChange K
  have hdim : Module.finrank K V = r := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b0
  obtain ⟨b,hb,hli⟩ : ∃ b : Basis (Fin r) K V,
      (∀ a, Q (b a) ≠ 0) ∧
        LinearIndependent K (fun p : P => Quadratic.symmetrySpanOperator Q (b p.1.1) (b p.1.2)) := by
    have h : ∃ b : Basis (Fin (Module.finrank K V)) K V,
        (∀ a, Q (b a) ≠ 0) ∧ LinearIndependent K
          (fun p : {p : Fin (Module.finrank K V) × Fin (Module.finrank K V) // p.1 < p.2} =>
            Quadratic.symmetrySpanOperator Q (b p.1.1) (b p.1.2)) :=
      Quadratic.exists_symmetrySpan_basis_family Q
        (L.residualScalarQuadratic_radical_eq_bot D (K := K) i)
    rw [hdim] at h
    exact h
  let hu (p : P) : IsUnit (Q (b p.1.1)) := isUnit_iff_ne_zero.mpr (hb p.1.1)
  choose d hN hOther using fun p : P =>
    L.reflectionResidualPair_derivative_realization D i hi K
      (b p.1.1) (b p.1.2) (hu p) m hm
  let family (p : P) := L.residualProductComponentDerivationMap D m hm i K (d p)
  let coords : Derivation κ (L.residualReducedQuadraticRing D i) K →ₗ[K]
      Matrix (Fin r) (Fin r) K :=
    { toFun := fun δ a c => δ (L.residualReducedQuadraticQuotient D i
        (Ideal.Quotient.mk _ (MvPolynomial.X (false,a,c))))
      map_add' := by intro δ δ'; ext a c; rfl
      map_smul' := by intro z δ; ext a c; rfl }
  have hcoeff (p : P) : (↑((hu p).unit⁻¹) : K) = (Q (b p.1.1))⁻¹ := by
    have hmul : (↑((hu p).unit⁻¹) : K) * Q (b p.1.1) = 1 := by
      exact (congrArg (fun z : K => (↑((hu p).unit⁻¹) : K) * z)
        (hu p).unit_spec).symm.trans (hu p).unit.inv_val
    calc
      _ = (↑((hu p).unit⁻¹) : K) * (Q (b p.1.1) * (Q (b p.1.1))⁻¹) := by
        rw [mul_inv_cancel₀ (hb p.1.1), mul_one]
      _ = ((↑((hu p).unit⁻¹) : K) * Q (b p.1.1)) * (Q (b p.1.1))⁻¹ :=
        (mul_assoc _ _ _).symm
      _ = _ := by rw [hmul, one_mul]
  have hmats (p : P) : coords (family p) =
      LinearMap.toMatrix b0 b0 (Quadratic.symmetrySpanOperator Q (b p.1.1) (b p.1.2)) := by
    ext a c
    change L.residualProductComponentDerivationMap D m hm i K (d p)
      (L.residualReducedQuadraticQuotient D i (Ideal.Quotient.mk _ (MvPolynomial.X (false,a,c)))) =
        LinearMap.toMatrix b0 b0
          ((Q (b p.1.1))⁻¹ • ((Q.polarBilin.flip (b p.1.1)).smulRight (b p.1.2) +
            (Q.polarBilin.flip (b p.1.2)).smulRight (b p.1.1))) a c
    have h := hN p false a c
    rw [hcoeff p] at h
    convert! h using 1 <;> rfl
  let eM : (V →ₗ[K] V) ≃ₗ[K] Matrix (Fin r) (Fin r) K := LinearMap.toMatrix b0 b0
  have hliM : LinearIndependent K
      (fun p : P => eM (Quadratic.symmetrySpanOperator Q (b p.1.1) (b p.1.2))) := by
    apply LinearIndependent.of_comp eM.symm.toLinearMap
    change LinearIndependent K (fun p : P =>
      eM.symm (eM (Quadratic.symmetrySpanOperator Q (b p.1.1) (b p.1.2))))
    simpa only [LinearEquiv.symm_apply_apply] using hli
  have hliFamily : LinearIndependent K family := by
    apply LinearIndependent.of_comp coords
    change LinearIndependent K (fun p : P => coords (family p))
    simpa only [hmats] using hliM
  letI : Module.Finite K (Derivation κ (L.residualReducedQuadraticRing D i) K) :=
    (L.residualReducedQuadraticDerivation_dimension D K i).1
  have hcard : Fintype.card P =
      Module.finrank K (Derivation κ (L.residualReducedQuadraticRing D i) K) := by
    have hc : Fintype.card P = Nat.choose r 2 := by
      have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin r)))
      simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin,
        ← Fintype.card_subtype] using h
    exact hc.trans ((Nat.choose_two_right r).trans
      (L.residualReducedQuadraticDerivation_dimension D K i).2.symm)
  let B := basisOfLinearIndependentOfCardEqFinrank' family hliFamily hcard
  refine ⟨B, fun p => ⟨d p, ?_, hOther p⟩⟩
  exact (congrArg (fun f : P → Derivation κ (L.residualReducedQuadraticRing D i) K => f p)
    (coe_basisOfLinearIndependentOfCardEqFinrank' family hliFamily hcard)).symm

include hi in
/-- Every own-component tangent has a source preimage with all
other natural component derivations whole zero. No global family section is chosen. -/
theorem residualComponentTangent_preimage (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    let eG := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    ∀ t : Derivation κ (L.residualReducedQuadraticRing D i) K,
      ∃ d : Derivation κ (L.componentResidueRing D m) K,
        L.residualProductComponentDerivationMap D m hm i K d = t ∧
        ∀ j : ℕ, i ≠ j →
        letI := L.residualModule D j
        letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j)) :=
          L.residualReducedQuadraticGroup D j
        let eJ := (Algebra.ofId κ K).comp
          (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D j))
        letI : Algebra (L.residualReducedQuadraticRing D j) K := eJ.toAlgebra
        L.residualProductComponentDerivationMap D m hm j K d = 0 := by
  classical
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eH := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
  dsimp only
  intro t
  obtain ⟨B,hB⟩ := L.residualComponentTangent_basis D i hi K m hm
  choose d hd hzero using hB
  refine ⟨∑ p, B.repr t p • d p, ?_, ?_⟩
  · calc
      L.residualProductComponentDerivationMap D m hm i K
          (∑ p, B.repr t p • d p) =
          ∑ p, B.repr t p • L.residualProductComponentDerivationMap D m hm i K (d p) := by
        simp only [map_sum, map_smul]
      _ = ∑ p, B.repr t p • B p := by
        apply Finset.sum_congr rfl
        intro p _
        exact congrArg (fun z => B.repr t p • z) (hd p)
      _ = t := B.sum_repr t
  · intro j hj
    letI := L.residualModule D j
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j)) :=
      L.residualReducedQuadraticGroup D j
    let eJ := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D j))
    letI : Algebra (L.residualReducedQuadraticRing D j) K := eJ.toAlgebra
    change L.residualProductComponentDerivationMap D m hm j K
      (∑ p, B.repr t p • d p) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro p _
    rw [map_smul, hzero p j hj, smul_zero]

end LocalDensityMass.BasedLattice
