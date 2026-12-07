import LocalDensityMass.Foundations.FlatDescent.GenericNormTensorCoordinates
import Mathlib.Data.Matrix.Basis

/-! Finite alternating tensors for the norm lattices B_s. -/
noncomputable section
open Module
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
section FiniteBasis
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

-- Only the missing finite upper-pair comparison. No half/inverse2 is used.
private theorem skew_basis_expansion (b : Basis (Fin n × Fin n) R M)
    (t : M)
    (hs : ∀ a c, b.repr t (c,a) = -b.repr t (a,c))
    (hd : ∀ a, b.repr t (a,a) = 0) :
    t = ∑ a : Fin n, ∑ c : Fin n,
      (if a < c then b.repr t (a,c) else 0) • (b (a,c)-b (c,a)) := by
  apply b.equivFun.injective
  ext p
  obtain ⟨i,j⟩ := p
  have he : b.equivFun (∑ a : Fin n, ∑ c : Fin n,
      (if a < c then b.repr t (a,c) else 0) • (b (a,c)-b (c,a))) (i,j) =
      (if i < j then b.repr t (i,j) else 0) -
        (if j < i then b.repr t (j,i) else 0) := by
    change (b.repr (∑ a : Fin n, ∑ c : Fin n,
      (if a < c then b.repr t (a,c) else 0) • (b (a,c)-b (c,a)))) (i,j) = _
    simp only [smul_sub,map_sum,map_sub,map_smul,Finsupp.finsetSum_apply,
      Finsupp.sub_apply,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,
      smul_eq_mul]
    simp [Finset.sum_sub_distrib,mul_ite,Prod.mk.injEq,ite_and,eq_comm]
  rw [he]
  change b.repr t (i,j) = _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij,not_lt_of_ge (le_of_lt hij)]
  · simp [hd]
  · simpa only [if_neg (not_lt_of_ge (le_of_lt hji)),if_pos hji,zero_sub] using hs j i
end FiniteBasis

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- All antisymmetric tensor sums keep both coefficient legs. -/
theorem specialNormTensorSquareMap_wedgeSum (i : ℕ)
    (c : Fin n × Fin n → Rₚ) :
    let b := L.normBasis D i
    let bR : Fin n → (Fin n → Rₚ) := fun a j => algebraMap A Rₚ ((b a).val j)
    L.specialNormTensorSquareMap D m q i
      (∑ a : Fin n, ∑ k : Fin n, c (a,k) •
        (((1:Rₚ) ⊗ₜ[A] (b a ⊗ₜ[A] b k))-((1:Rₚ) ⊗ₜ[A] (b k ⊗ₜ[A] b a)))) =
      ∑ a : Fin n, ∑ k : Fin n, c (a,k) •
        (Matrix.vecMulVec (bR a) (bR k)-Matrix.vecMulVec (bR k) (bR a)) := by
  dsimp only
  simp only [map_sum,map_smul,map_sub,L.specialNormTensorSquareMap_tmul,one_mul]
  rfl

include hm hq in
/-- Wall scaled log is the finite upper-wedge sum in its same B_s basis.
No tensor, basis, skewness, range, block or derivative certificate is supplied. -/
theorem specialWallMinimum_scaledLog_wedgeSum
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    let u := B.point LR (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm).ne_zero
    let d := L.specialTangentDerivation D m q ell
    let b := L.normBasis D B.scale
    let bR : Fin n → (Fin n → Rₚ) := fun a j => algebraMap A Rₚ ((b a).val j)
    ∃ c : Fin n × Fin n → Rₚ,
      (∀ a k, k ≤ a → c (a,k) = 0) ∧
      (algebraMap A Rₚ D.uniformizer)^B.scale • (u.inverse * u.matrix.map d) =
        (∑ a : Fin n, ∑ k : Fin n, c (a,k) •
          (Matrix.vecMulVec (bR a) (bR k)-Matrix.vecMulVec (bR k) (bR a))) * LR.gram := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ := L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  let u := B.point LR (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm).ne_zero
  let d := L.specialTangentDerivation D m q ell
  obtain ⟨t,ht,hC,hd⟩ :=
    L.specialWallMinimum_scaledLog_skewTensor D m hm q hq g hg ell
  let b := L.normBasis D B.scale
  let bt := (b.tensorProduct b).baseChange Rₚ
  let bR : Fin n → (Fin n → Rₚ) := fun a j => algebraMap A Rₚ ((b a).val j)
  let c : Fin n × Fin n → Rₚ := fun p => if p.1 < p.2 then bt.repr t p else 0
  have hs (a k : Fin n) : bt.repr t (k,a) = -bt.repr t (a,k) := by
    change L.specialNormTensorCoordinates D m q B.scale t (k,a) =
      -L.specialNormTensorCoordinates D m q B.scale t (a,k)
    exact congrArg (fun M : Matrix (Fin n) (Fin n) Rₚ => M a k) hC
  have hdiag (a : Fin n) : bt.repr t (a,a) = 0 := by
    change L.specialNormTensorCoordinates D m q B.scale t (a,a) = 0
    exact hd a
  have hb (a k : Fin n) : bt (a,k) = (1:Rₚ) ⊗ₜ[A] (b a ⊗ₜ[A] b k) := by
    simp only [bt,Basis.baseChange_apply,Basis.tensorProduct_apply]
  have he : t = ∑ a : Fin n, ∑ k : Fin n, c (a,k) •
      (((1:Rₚ) ⊗ₜ[A] (b a ⊗ₜ[A] b k))-((1:Rₚ) ⊗ₜ[A] (b k ⊗ₜ[A] b a))) := by
    simpa only [hb,c] using skew_basis_expansion bt t hs hdiag
  have htheta : L.specialNormTensorSquareMap D m q B.scale
      (∑ a : Fin n, ∑ k : Fin n, c (a,k) •
        (((1:Rₚ) ⊗ₜ[A] (b a ⊗ₜ[A] b k))-((1:Rₚ) ⊗ₜ[A] (b k ⊗ₜ[A] b a)))) =
      ∑ a : Fin n, ∑ k : Fin n, c (a,k) •
        (Matrix.vecMulVec (bR a) (bR k)-Matrix.vecMulVec (bR k) (bR a)) := by
    dsimp only [bR]
    simp only [map_sum,map_smul,map_sub,L.specialNormTensorSquareMap_tmul,one_mul]
    rfl
  refine ⟨c,?_,?_⟩
  · intro a k hka
    simp only [c,not_lt.mpr hka,ite_false]
  · calc
      _ = L.specialNormTensorSquareMap D m q B.scale t * LR.gram := ht
      _ = L.specialNormTensorSquareMap D m q B.scale
          (∑ a : Fin n, ∑ k : Fin n, c (a,k) •
            (((1:Rₚ) ⊗ₜ[A] (b a ⊗ₜ[A] b k))-((1:Rₚ) ⊗ₜ[A] (b k ⊗ₜ[A] b a)))) *
          LR.gram := congrArg (fun x => L.specialNormTensorSquareMap D m q B.scale x *
            LR.gram) he
      _ = _ := congrArg (fun M : Matrix (Fin n) (Fin n) Rₚ => M * LR.gram) htheta

-- This finite sum is not yet an element of the literal
-- R tensor_A JL with its whole F/FracR/rho image proved.
end LocalDensityMass.BasedLattice
