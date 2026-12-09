import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalLieImage
import LocalDensityMass.Foundations.FlatDescent.GenericNormTensorAlternation

/-! The Wall finite sum as an element of R tensor_A rho(JL). -/
noncomputable section
open Module
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- Same internally selected minimum Wall logarithm has a physical tensor
preimage. No basis,tensor,range,derivative or model certificate is supplied. -/
theorem specialWallMinimum_log_mem_physicalLieTensorRange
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
    ∃ t : Rₚ ⊗[A] L.integralExteriorLieImage D,
      L.specialPhysicalLieTensorMap D m hm q hq t =
        (u.inverse*u.matrix.map d).map (algebraMap Rₚ (FractionRing Rₚ)) := by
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
  let f := algebraMap Rₚ (FractionRing Rₚ)
  let p := algebraMap A (FractionRing Rₚ) D.uniformizer
  let H := L.gram.map (algebraMap A (FractionRing Rₚ))
  let logK := (u.inverse*u.matrix.map d).map f
  let b := L.normBasis D B.scale
  let bK : Fin n → Fin n → FractionRing Rₚ := fun a j =>
    algebraMap A (FractionRing Rₚ) ((b a).val j)
  let W (a k : Fin n) := Matrix.vecMulVec (bK a) (bK k)-Matrix.vecMulVec (bK k) (bK a)
  let z (a k : Fin n) : L.integralExteriorLieImage D :=
    ⟨((algebraMap A F D.uniformizer)⁻¹^B.scale) •
      ((Matrix.vecMulVec (fun j => algebraMap A F ((b a).val j))
          (fun j => algebraMap A F ((b k).val j)) -
        Matrix.vecMulVec (fun j => algebraMap A F ((b k).val j))
          (fun j => algebraMap A F ((b a).val j))) * L.gram.map (algebraMap A F)),
      L.scaledWedge_matrix_mem_integralExteriorLieImage D B.scale (b a) (b k)⟩
  obtain ⟨c,_,hc⟩ := L.specialWallMinimum_scaledLog_wedgeSum D m hm q hq g hg ell
  let t : Rₚ ⊗[A] L.integralExteriorLieImage D := ∑ a, ∑ k, c (a,k) ⊗ₜ[A] z a k
  have hz (a k : Fin n) :
      L.specialPhysicalLieTensorMap D m hm q hq ((1:Rₚ) ⊗ₜ[A] z a k) =
        (p⁻¹^B.scale) • (W a k*H) :=
    L.specialPhysicalLieTensorMap_scaledWedge D m hm q hq B.scale (b a) (b k)
  have hf (a : A) : f (algebraMap A Rₚ a) = algebraMap A (FractionRing Rₚ) a :=
    (IsScalarTower.algebraMap_apply A Rₚ (FractionRing Rₚ) a).symm
  have hp : p ≠ 0 := by
    dsimp only [p]
    rw [IsScalarTower.algebraMap_apply A Rₚ (FractionRing Rₚ)]
    intro heq
    exact (L.specialPrime_uniformizer D m q hq hm).ne_zero
      ((IsFractionRing.injective Rₚ (FractionRing Rₚ))
        (heq.trans (map_zero (algebraMap Rₚ (FractionRing Rₚ))).symm))
  have hcK : p^B.scale • logK = (∑ a, ∑ k, c (a,k) • W a k)*H := by
    let fm : Matrix (Fin n) (Fin n) Rₚ →ₐ[Rₚ]
        Matrix (Fin n) (Fin n) (FractionRing Rₚ) :=
      (Algebra.ofId Rₚ (FractionRing Rₚ)).mapMatrix
    let bR : Fin n → Fin n → Rₚ := fun a j => algebraMap A Rₚ ((b a).val j)
    have hW (a k : Fin n) : fm
        (Matrix.vecMulVec (bR a) (bR k)-Matrix.vecMulVec (bR k) (bR a)) = W a k := by
      ext j l
      change f (algebraMap A Rₚ ((b a).val j)*algebraMap A Rₚ ((b k).val l)-
        algebraMap A Rₚ ((b k).val j)*algebraMap A Rₚ ((b a).val l)) =
          algebraMap A (FractionRing Rₚ) ((b a).val j)*
            algebraMap A (FractionRing Rₚ) ((b k).val l)-
          algebraMap A (FractionRing Rₚ) ((b k).val j)*
            algebraMap A (FractionRing Rₚ) ((b a).val l)
      simp only [map_sub,map_mul,hf]
    have hH : fm LR.gram = H := by
      ext j l
      change f (algebraMap A Rₚ (L.gram j l)) =
        algebraMap A (FractionRing Rₚ) (L.gram j l)
      exact hf _
    have hlog : fm (u.inverse*u.matrix.map d) = logK := rfl
    have hc0 : (algebraMap A Rₚ D.uniformizer)^B.scale •
        (u.inverse*u.matrix.map d) =
          (∑ a, ∑ k, c (a,k) •
            (Matrix.vecMulVec (bR a) (bR k)-Matrix.vecMulVec (bR k) (bR a)))*LR.gram := hc
    have he := congrArg fm hc0
    rw [map_smul,hlog,map_mul,hH] at he
    have he' : (algebraMap A Rₚ D.uniformizer)^B.scale • logK =
        (∑ a, ∑ k, c (a,k) • W a k)*H := by
      simpa only [map_sum,map_smul,hW] using he
    have hscale : (algebraMap A Rₚ D.uniformizer)^B.scale • logK =
        p^B.scale • logK := by
      rw [← IsScalarTower.algebraMap_smul (FractionRing Rₚ)
        ((algebraMap A Rₚ D.uniformizer)^B.scale),map_pow,hf]
    exact hscale.symm.trans he'
  have hs (a k : Fin n) : c (a,k) ⊗ₜ[A] z a k =
      c (a,k) • ((1:Rₚ) ⊗ₜ[A] z a k) := by
    simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  refine ⟨t,?_⟩
  calc
    _ = ∑ a, ∑ k, c (a,k) • ((p⁻¹^B.scale) • (W a k*H)) := by
      simp only [t,map_sum,hs,map_smul,hz]
    _ = (p⁻¹^B.scale) • ((∑ a, ∑ k, c (a,k) • W a k)*H) := by
      simp only [Finset.sum_mul,Matrix.smul_mul,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro k _
      exact smul_comm _ _ _
    _ = (p⁻¹^B.scale) • (p^B.scale • logK) := congrArg (fun M : Matrix (Fin n) (Fin n) (FractionRing Rₚ) =>
        (p⁻¹^B.scale) • M) hcK.symm
    _ = _ := by rw [smul_smul,← mul_pow,inv_mul_cancel₀ hp,one_pow,one_smul]

end LocalDensityMass.BasedLattice
