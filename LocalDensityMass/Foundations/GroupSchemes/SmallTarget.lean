import LocalDensityMass.Foundations.GroupSchemes.WholeRhoTranslation
import LocalDensityMass.LocalDensity.Dyadic.DensityPointLifting

/-! Relative smooth lifting of whole rho targets that vanish in the residue field. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
namespace DyadicBase
variable (D : DyadicBase A κ)

/-- The residue map, with the residue A-action. -/
def densityResidueReduction (r : ℕ) (hr : 0<r) :
    letI : Algebra A κ := D.reduction.toAlgebra
    CongruenceRing D.uniformizer r →ₐ[A] κ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let f : A →ₐ[A] κ := {D.reduction with commutes' := fun _ => rfl}
  have hI : ∀ x, x ∈ Ideal.span {D.uniformizer ^ r} → f x=0 := by
    change Ideal.span {D.uniformizer ^ r} ≤ RingHom.ker D.reduction
    rw [D.reduction_kernel]
    exact Ideal.span_singleton_le_span_singleton.mpr
      (by simpa only [pow_one] using pow_dvd_pow D.uniformizer (Nat.succ_le_of_lt hr))
  exact Ideal.Quotient.liftₐ _ f hI

@[simp]
theorem density_residueReduction_mk (r : ℕ) (hr : 0<r) (a : A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    D.densityResidueReduction r hr (Ideal.Quotient.mk _ a)=D.reduction a := rfl

theorem density_residueReduction_surjective (r : ℕ) (hr : 0<r) :
    letI : Algebra A κ := D.reduction.toAlgebra
    Function.Surjective (D.densityResidueReduction r hr) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro x
  obtain ⟨a,rfl⟩ := D.reduction_surjective x
  exact ⟨Ideal.Quotient.mk _ a,rfl⟩

/-- The entire kernel is nilpotent, without a caller certificate. -/
theorem density_residueReduction_kernel_nilpotent (r : ℕ) (hr : 0<r) :
    letI : Algebra A κ := D.reduction.toAlgebra
    IsNilpotent (RingHom.ker (D.densityResidueReduction r hr).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let R := CongruenceRing D.uniformizer r
  let p : A →+* R := Ideal.Quotient.mk _
  let K := RingHom.ker (D.densityResidueReduction r hr).toRingHom
  let J : Ideal R := Ideal.span {p D.uniformizer}
  have hK : K ≤ J := by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : D.reduction a=0 := hx
    have had : D.uniformizer ∣ a := by
      apply Ideal.mem_span_singleton.mp
      rw [←D.reduction_kernel]
      exact ha
    exact Ideal.mem_span_singleton.mpr (map_dvd p had)
  have hp : (p D.uniformizer)^r=0 := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hpow (k : ℕ) : K^k ≤ J^k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [pow_succ,pow_succ]
      exact mul_le_mul' ih hK
  refine ⟨r,le_antisymm ?_ bot_le⟩
  calc K^r ≤ J^r := hpow r
       _ = ⊥ := by simp only [J,Ideal.span_singleton_pow,hp,Ideal.span_singleton_zero]
end DyadicBase

namespace BasedLattice
variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance smallTargetEndAddGroup : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance smallTargetFormsAddGroup : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A
local instance smallRhoSMul :
    SMul L.formsParameterRing (L.unitOpenRing D) :=
  (L.unitRhoAlgebra D).toSMul
local instance smallRhoModule :
    Module L.formsParameterRing (L.unitOpenRing D) :=
  @Algebra.toModule L.formsParameterRing (L.unitOpenRing D) _ _
    (L.unitRhoAlgebra D)

/-- Every whole target with zero residue has a unit preimage. -/
theorem density_SmallTarget_exists (r : ℕ) (hr : 0<r)
    (t : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)
    (ht : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) t=0) :
    ∃ u : L.stableTensorUnits D (CongruenceRing D.uniformizer r),
      L.stableTensorRhoDifference D _ u.val.val.snd=t := by
  let R := CongruenceRing D.uniformizer r
  let C := L.formsParameterRing
  let B := L.unitOpenRing D
  letI : Algebra A κ := D.reduction.toAlgebra
  let q := D.densityResidueReduction r hr
  let b := L.stableFormsTensorBasis D R
  let θ : C →ₐ[A] R := MvPolynomial.aeval (fun j => b.repr t j)
  let z : C →ₐ[A] κ := MvPolynomial.aeval (fun _ => (0:κ))
  have hq : q.comp θ=z := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    have h := L.stableFormsTensorBasis_natural D R q t j
    have ht' : TensorProduct.map q.toLinearMap LinearMap.id t=0 := by
      simpa only [ScalarExtension.map,LinearMap.rTensor_def] using ht
    simpa only [ht',map_zero,Finsupp.zero_apply] using h
  letI : Algebra C R := θ.toAlgebra
  letI : Algebra C κ := z.toAlgebra
  letI : IsScalarTower A C R := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  letI : IsScalarTower A C κ := IsScalarTower.of_algebraMap_eq fun a => (z.commutes a).symm
  letI := L.unitRhoAlgebra D
  letI : IsScalarTower A C B := L.unitRhoAlgebra_tower D
  let qC : R →ₐ[C] κ := {q.toRingHom with commutes' := fun c => AlgHom.congr_fun hq c}
  let f0 : B →ₐ[A] κ := (L.unitOpenPointEquiv D κ).symm 1
  have hf0 : f0.comp (L.unitRhoCoordinateMap D)=z := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,L.unitRhoCoordinateMap_point D κ]
    rw [show L.unitOpenPointEquiv D κ f0=1 from
      (L.unitOpenPointEquiv D κ).apply_symm_apply 1]
    change (L.stableFormsTensorBasis D κ).repr
      (L.stableTensorRhoDifference D κ (1:L.stableTensorUnits D κ).val.val.snd) j=z (MvPolynomial.X j)
    rw [L.stableTensorUnits_rho_one D κ,map_zero,Finsupp.zero_apply]
    exact (MvPolynomial.aeval_X (R:=A)
      (fun _ : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n)) => (0:κ)) j).symm
  let fC : B →ₐ[C] κ := {f0.toRingHom with commutes' := fun c => AlgHom.congr_fun hf0 c}
  letI : Algebra.Smooth C B := L.unitRho_smooth D
  let g := Algebra.FormallySmooth.liftOfSurjective fC qC
    (D.density_residueReduction_surjective r hr)
    (D.density_residueReduction_kernel_nilpotent r hr)
  let gA : B →ₐ[A] R := g.restrictScalars A
  let u := L.unitOpenPointEquiv D R gA
  refine ⟨u,?_⟩
  apply b.repr.injective
  ext j
  have hp : gA (L.unitRhoCoordinateMap D (MvPolynomial.X j))=
      b.repr (L.stableTensorRhoDifference D R u.val.val.snd) j :=
    L.unitRhoCoordinateMap_point D R gA j
  change b.repr (L.stableTensorRhoDifference D R u.val.val.snd) j=b.repr t j
  rw [←hp]
  exact (g.commutes (MvPolynomial.X j)).trans
    (MvPolynomial.aeval_X (R:=A)
      (fun j : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n)) => b.repr t j) j)
/-- The full zero-fibre point set is equivalent to each small-target fibre. -/
def densitySmallTargetPointEquiv (r : ℕ) (hr : 0<r)
    (t : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)
    (ht : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) t=0) :
    (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) ≃
      {u : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
        L.stableTensorRhoDifference D _ u.val.val.snd=t} := by
  let u := Classical.choose (L.density_SmallTarget_exists D r hr t ht)
  have hu := Classical.choose_spec (L.density_SmallTarget_exists D r hr t ht)
  exact (L.wholeRhoTranslatePointEquiv D _ u).trans
    (Set.equivOfEq (by ext v; rw [hu]))

/-- Exact whole-fibre cardinality. The small-target lift is constructed internally. -/
theorem density_SmallTargetPoint_card (r : ℕ) (hr : 0<r)
    (t : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)
    (ht : letI : Algebra A κ := D.reduction.toAlgebra
      ScalarExtension.map (D.densityResidueReduction r hr) t=0) :
    Nat.card {u : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
      L.stableTensorRhoDifference D _ u.val.val.snd=t}=
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) :=
  Nat.card_congr (L.densitySmallTargetPointEquiv D r hr t ht).symm
end BasedLattice
end LocalDensityMass
