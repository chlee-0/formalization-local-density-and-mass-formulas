import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalMatrixTensor
import LocalDensityMass.LocalDensity.Dyadic.PhysicalExterior
import LocalDensityMass.Foundations.FlatDescent.GenericNormTensorAlternation

/-! Physical image. The module is rho(JL),
with R on the left. -/
noncomputable section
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

/-- Source rho(JL),included before the whole matrix tensor Iso. -/
def specialPhysicalLieTensorMap :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    Rₚ ⊗[A] L.integralExteriorLieImage D →ₗ[Rₚ]
      Matrix (Fin n) (Fin n) (FractionRing Rₚ) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (L.specialPhysicalMatrixTensorEquiv D m hm q hq).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : Rₚ →ₗ[Rₚ] Rₚ)
      (L.integralExteriorLieImage D).subtype)

/-- Every tensor keeps both coefficient legs. -/
theorem specialPhysicalLieTensorMap_tmul (r : Rₚ)
    (x : L.integralExteriorLieImage D) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialPhysicalLieTensorMap D m hm q hq (r ⊗ₜ[A] x) =
      fun j k => algebraMap Rₚ (FractionRing Rₚ) r *
        L.specialFractionCoefficient D m hm q hq (x.val j k) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  change L.specialPhysicalMatrixTensorEquiv D m hm q hq (r ⊗ₜ[A] x.val) = _
  exact L.specialPhysicalMatrixTensorEquiv_tmul D m hm q hq r x.val

/-- Every scaled-wedge generator keeps its physical tensor image.
The only inverse uniformizer is in F and canonical FracR,never in R. -/
theorem specialPhysicalLieTensorMap_scaledWedge (i : ℕ)
    (v w : L.normLattice D.uniformizer i) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialPhysicalLieTensorMap D m hm q hq
      ((1:Rₚ) ⊗ₜ[A] (⟨((algebraMap A F D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A F (v.val j))
            (fun j => algebraMap A F (w.val j)) -
          Matrix.vecMulVec (fun j => algebraMap A F (w.val j))
            (fun j => algebraMap A F (v.val j))) * L.gram.map (algebraMap A F)),
          L.scaledWedge_matrix_mem_integralExteriorLieImage D i v w⟩ :
        L.integralExteriorLieImage D)) =
      ((algebraMap A (FractionRing Rₚ) D.uniformizer)⁻¹^i) •
        ((Matrix.vecMulVec (fun j => algebraMap A (FractionRing Rₚ) (v.val j))
            (fun j => algebraMap A (FractionRing Rₚ) (w.val j)) -
          Matrix.vecMulVec (fun j => algebraMap A (FractionRing Rₚ) (w.val j))
            (fun j => algebraMap A (FractionRing Rₚ) (v.val j))) *
          L.gram.map (algebraMap A (FractionRing Rₚ))) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  rw [L.specialPhysicalLieTensorMap_tmul]
  ext j k
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.sub_apply,
    Matrix.vecMulVec_apply,Matrix.map_apply,map_one,one_mul,map_mul,map_sum,
    map_sub,map_pow,map_inv₀,L.specialFractionCoefficient_integral]

-- Next: exact scaled-wedge generator equation through all A/F/R/FracR
-- Legs;Wall finite-sum tensor witness;conjugation;same moved-rank induction;
-- Quotient/faithfully-flat reflection. None is supplied as a premise.
end LocalDensityMass.BasedLattice
