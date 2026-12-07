import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalLieLog
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Physical Lie inclusion from the cotangent dual. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Matrix CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
section QuotientReflection
variable {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [Module.FaithfullyFlat A R] [AddCommGroup M] [Module A M]
-- The quotient is an A-module. The rho(JL) is not an F-subspace.
private theorem physical_mem_of_tensor_image (I : Submodule A M) (x : M)
    (ht : (1:R) ⊗ₜ[A] x ∈ LinearMap.range
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : R →ₗ[R] R) I.subtype)) :
    x ∈ I := by
  let inc := TensorProduct.AlgebraTensorModule.map (LinearMap.id : R →ₗ[R] R) I.subtype
  let qt := TensorProduct.AlgebraTensorModule.map (LinearMap.id : R →ₗ[R] R) I.mkQ
  obtain ⟨t,ht⟩ := ht
  have hc : qt.comp inc = 0 := by
    apply LinearMap.ext
    intro u
    change qt (inc u) = 0
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero inc,map_zero qt]
    | tmul r y =>
      change r ⊗ₜ[A] I.mkQ y.val = 0
      rw [show I.mkQ y.val = 0 from (Submodule.Quotient.mk_eq_zero I).mpr y.property]
      simp only [TensorProduct.tmul_zero]
    | add u v hu hv =>
      rw [map_add inc u v,map_add qt (inc u) (inc v),hu,hv,add_zero]
  have hz : (1:R) ⊗ₜ[A] I.mkQ x = 0 := by
    change qt ((1:R) ⊗ₜ[A] x) = 0
    rw [← ht]
    exact LinearMap.congr_fun hc t
  have hq : I.mkQ x = 0 := by
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := R) (M ⧸ I)
    simpa only [TensorProduct.mk_apply,TensorProduct.tmul_zero] using hz
  exact (Submodule.Quotient.mk_eq_zero I).mp hq
end QuotientReflection
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] Over.cartesianMonoidalCategory specialPrime_prime

include hm in
/-- Every identity-cotangent dual matrix belongs to the rho(JL).
The special-fibre prime and all stalk/flatness/tensor data are constructed internally. -/
theorem identityDualMatrix_mem_integralExteriorLieImage
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    (L.identityDualMatrix D m ell).map (algebraMap A F) ∈
      L.integralExteriorLieImage D := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : GrpObj (AffineEtaleReduction.affine (A := A) B) :=
    (L.geometricDilatationStage D m).group
  letI : Algebra A κ := D.reduction.toAlgebra
  let C := L.componentResidueRing D m
  letI : Algebra κ C := L.componentResidueRingAlgebra D m
  let ε : C →ₐ[κ] κ := Algebra.TensorProduct.lift (AlgHom.id κ κ)
    ((Algebra.ofId A κ).comp (AffineEtaleReduction.counit (A := A) B))
    (fun _ _ => Commute.all _ _)
  letI : Nontrivial C := ε.toRingHom.domain_nontrivial
  obtain ⟨⟨q,hq⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal C)) bot_ne_top
  letI : q.IsPrime := hq.isPrime
  let R := Localization.AtPrime (L.specialPrime D m q)
  letI : IsDomain R := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A R := (L.specialPrime_faithfullyFlat D m q).2
  let K := FractionRing R
  let f := algebraMap R K
  let g : NaiveOrthogonal.Point L.gram R := L.specialPoint D m q
  let d := L.specialTangentDerivation D m q ell
  let X := L.identityDualMatrix D m ell
  let XF := X.map (algebraMap A F)
  let I := L.integralExteriorLieImage D
  let Φ := L.specialPhysicalLieTensorMap D m hm q hq
  let inc := TensorProduct.AlgebraTensorModule.map (LinearMap.id : R →ₗ[R] R) I.subtype
  have hd : g.matrix.map d = g.matrix*X.map (algebraMap A R) :=
    L.specialTangentDerivation_matrix D m q ell
  have hlogR : g.inverse*g.matrix.map d = X.map (algebraMap A R) := by
    rw [hd,← Matrix.mul_assoc,g.inverse_mul,Matrix.one_mul]
  have hlogK : (g.inverse*g.matrix.map d).map f = X.map (algebraMap A K) := by
    rw [hlogR]
    ext i j
    exact (IsScalarTower.algebraMap_apply A R K (X i j)).symm
  have hX : L.specialPhysicalMatrixTensorEquiv D m hm q hq ((1:R) ⊗ₜ[A] XF) =
      X.map (algebraMap A K) := by
    rw [L.specialPhysicalMatrixTensorEquiv_tmul]
    ext i j
    change algebraMap R K 1 * L.specialFractionCoefficient D m hm q hq
      (algebraMap A F (X i j)) = algebraMap A K (X i j)
    rw [map_one,one_mul,L.specialFractionCoefficient_integral]
  obtain ⟨t,ht⟩ := L.specialPoint_log_mem_physicalLieTensorRange D m hm q hq ell g
  have hinc : inc t = (1:R) ⊗ₜ[A] XF := by
    apply (L.specialPhysicalMatrixTensorEquiv D m hm q hq).injective
    change Φ t = L.specialPhysicalMatrixTensorEquiv D m hm q hq ((1:R) ⊗ₜ[A] XF)
    exact ht.trans (hlogK.trans hX.symm)
  exact physical_mem_of_tensor_image (R := R) I XF ⟨t,hinc⟩
end LocalDensityMass.BasedLattice
