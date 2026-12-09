import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernel
import LocalDensityMass.Manuscript.Section06.ExteriorCotangentEquivalence
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.IntegralMuScheme
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisHopfCore

/-! The same integral psi kernel and source cotangent dual. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
open IsLocalRing AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

/-- Two-sided dual-number unit,using epsilon-square-zero. -/
def kernelDualUnit (v : LinearMap.ker (L.stablePsi D)) :
    L.stableTensorUnits D (DualNumber A) := by
  let X : DualNumber A ⊗[A] L.stableEnd D := DualNumber.eps ⊗ₜ[A] v.val
  let Y : DualNumber A ⊗[A] L.stableEnd D := (-DualNumber.eps) ⊗ₜ[A] v.val
  have hXY : X*Y=0 := by
    change (DualNumber.eps ⊗ₜ[A] v.val)*((-DualNumber.eps) ⊗ₜ[A] v.val)=0
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_neg,DualNumber.eps_mul_eps,neg_zero,TensorProduct.zero_tmul]
  have hYX : Y*X=0 := by
    change ((-DualNumber.eps) ⊗ₜ[A] v.val)*(DualNumber.eps ⊗ₜ[A] v.val)=0
    rw [Algebra.TensorProduct.tmul_mul_tmul,neg_mul,DualNumber.eps_mul_eps,neg_zero,TensorProduct.zero_tmul]
  have hsum : X+Y=0 := by
    change (DualNumber.eps ⊗ₜ[A] v.val)+((-DualNumber.eps) ⊗ₜ[A] v.val)=0
    rw [←TensorProduct.add_tmul,add_neg_cancel,TensorProduct.zero_tmul]
  have hsum' : Y+X=0 := (add_comm Y X).trans hsum
  exact {
    val := L.unitMonoidPoint D (DualNumber A) X
    inv := L.unitMonoidPoint D (DualNumber A) Y
    val_inv := by
      rw [L.unitMonoidPoint_mul,hsum,hXY,zero_add]
      rfl
    inv_val := by
      rw [L.unitMonoidPoint_mul,hsum',hYX,zero_add]
      rfl }

/-- Every psi-kernel vector defines a point of the entire rho zero fibre. -/
def kernelWholePoint (v : LinearMap.ker (L.stablePsi D)) :
    L.wholeRhoFibreRing D →ₐ[A] DualNumber A :=
  (L.wholeRhoFibrePointEquiv D (DualNumber A)).symm
    ⟨L.kernelDualUnit D v,by
      change L.stableTensorPhi D (DualNumber A) (DualNumber.eps ⊗ₜ[A] v.val)+
        L.stableTensorPsi D (DualNumber A) (DualNumber.eps ⊗ₜ[A] v.val)=0
      rw [L.stableTensorPhi_tmul D (DualNumber A),
        L.stableTensorPsi_tmul D (DualNumber A),DualNumber.eps_mul_eps,
        TensorProduct.zero_tmul,v.property,TensorProduct.tmul_zero,zero_add]⟩

/-- The full formal unit is the constructed two-sided epsilon unit. -/
theorem kernelWholePoint_unit (v : LinearMap.ker (L.stablePsi D)) :
    (L.wholeRhoFibrePointEquiv D (DualNumber A) (L.kernelWholePoint D v)).val=
      L.kernelDualUnit D v :=
  congrArg Subtype.val ((L.wholeRhoFibrePointEquiv D (DualNumber A)).apply_symm_apply _)

/-- Every coefficient is the same epsilon multiple of the kernel vector. -/
theorem kernelWholePoint_coordinate (v : LinearMap.ker (L.stablePsi D))
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    L.kernelWholePoint D v (L.wholeRhoEndCoordinate D j)=
      (L.smoothStageBasis (L.stabilizationIndex D)).repr v.val j • (DualNumber.eps : DualNumber A) := by
  rw [←L.wholeRhoEndCoordinate_point D (DualNumber A),L.kernelWholePoint_unit D]
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  exact Module.Basis.baseChange_repr_tmul (DualNumber A) b DualNumber.eps v.val j

/-- The entire whole point specializes to the identity at epsilon zero. -/
theorem kernelWholePoint_fst (v : LinearMap.ker (L.stablePsi D)) :
    (fstHom A A A).comp (L.kernelWholePoint D v)=L.wholeRhoIdentityPoint D := by
  apply Ideal.Quotient.algHom_ext A
  apply (PrincipalOpen.pointEquiv (L.unitDeterminantPolynomial D)).injective
  apply Subtype.ext
  simp only [PrincipalOpen.pointEquiv,Equiv.coe_fn_mk]
  funext j
  change (L.kernelWholePoint D v (L.wholeRhoEndCoordinate D j)).fst=
    L.wholeRhoIdentityPoint D (L.wholeRhoEndCoordinate D j)
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  have hc : L.kernelWholePoint D v (L.wholeRhoEndCoordinate D j)=
      b.repr v.val j • (DualNumber.eps : DualNumber A) :=
    L.kernelWholePoint_coordinate D v j
  rw [hc,L.wholeRhoIdentityPoint_coordinate D]
  change (b.repr v.val j)*(0:A)=0
  exact mul_zero _

variable [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance choKernelCotangentSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
local notation "Sₘ" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "εₘ" => counit (A := A) Sₘ
local notation "Mₘ" => identityDifferential (A := A) Sₘ

/-- The kernel vector gives a dual point of the same algebra. -/
def kernelDualCoordinates (v : LinearMap.ker (L.stablePsi D)) :
    Sₘ →ₐ[A] DualNumber A :=
  (L.kernelWholePoint D v).comp (L.wholeRhoToSourceCoordinateMap D m)

/-- The whole coordinate composite recovers the epsilon point. -/
theorem kernelDualCoordinates_whole (v : LinearMap.ker (L.stablePsi D)) :
    (L.kernelDualCoordinates D m v).comp
      (L.smoothModelToWholeRhoCoordinateMap D m hm)=L.kernelWholePoint D v := by
  change (L.kernelWholePoint D v).comp
    ((L.wholeRhoToSourceCoordinateMap D m).comp
      (L.smoothModelToWholeRhoCoordinateMap D m hm))=_
  rw [L.wholeRhoCoordinate_composite D m hm,AlgHom.comp_id]

include hm in
/-- The entire source dual point has the same counit as its first component. -/
theorem kernelDualCoordinates_fst (v : LinearMap.ker (L.stablePsi D)) :
    (fstHom A A A).comp (L.kernelDualCoordinates D m v)=εₘ := by
  change ((fstHom A A A).comp (L.kernelWholePoint D v)).comp
    (L.wholeRhoToSourceCoordinateMap D m)=_
  rw [L.kernelWholePoint_fst D,←L.wholeRhoIdentityPoint_counit D m hm]
  change (εₘ).comp ((L.smoothModelToWholeRhoCoordinateMap D m hm).comp
    (L.wholeRhoToSourceCoordinateMap D m))=_
  rw [L.smooth_model_coordinate_composite D m hm,AlgHom.comp_id]

section ActualCounitAdapter
variable {B : Type u} [CommRing B] [Algebra A B]
  (ε : B →ₐ[A] A) (φ : B →ₐ[A] DualNumber A)
  (hφ : (fstHom A A A).comp φ=ε)
private def kernelCounitDerivation : letI := ε.toAlgebra; Derivation A B A := by
  letI := ε.toAlgebra
  exact {
    toLinearMap := {
      toFun := fun b => (φ b).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun a x => by rw [map_smul]; rfl }
    map_one_eq_zero' := by change (φ 1).snd=0; rw [map_one]; rfl
    leibniz' := fun x y => by
      have hf (b : B) : (φ b).fst=ε b := AlgHom.congr_fun hφ b
      change (φ (x*y)).snd=ε x*(φ y).snd+ε y*(φ x).snd
      rw [map_mul]
      change (φ x).fst*(φ y).snd+(φ x).snd*(φ y).fst=_
      rw [hf,hf,mul_comm _ (ε y)] }
private def kernelCotangentFunctional : IdentityDifferential.Module B ε →ₗ[A] A := by
  letI := ε.toAlgebra
  letI : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq (fun a => (ε.commutes a).symm)
  exact (TensorProduct.isBaseChange B Ω[B⁄A] A).lift
    (kernelCounitDerivation ε φ hφ).liftKaehlerDifferential
private theorem kernelCotangentFunctional_d (b : B) :
    kernelCotangentFunctional ε φ hφ (IdentityDifferential.d B ε b)=(φ b).snd := by
  letI := ε.toAlgebra
  letI : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq (fun a => (ε.commutes a).symm)
  let δ := kernelCounitDerivation ε φ hφ
  change (TensorProduct.isBaseChange B Ω[B⁄A] A).lift δ.liftKaehlerDifferential
    ((TensorProduct.mk B A Ω[B⁄A] 1) (KaehlerDifferential.D A B b))=_
  exact ((TensorProduct.isBaseChange B Ω[B⁄A] A).lift_eq
    δ.liftKaehlerDifferential (KaehlerDifferential.D A B b)).trans
      (Derivation.liftKaehlerDifferential_comp_D δ b)
end ActualCounitAdapter

/-- Cotangent functional from the same psi-kernel vector, without a caller lift. -/
def kernelCotangent (v : LinearMap.ker (L.stablePsi D)) : Mₘ →ₗ[A] A :=
  kernelCotangentFunctional εₘ (L.kernelDualCoordinates D m v)
    (L.kernelDualCoordinates_fst D m hm v)

/-- Every coordinate differential evaluates to the constructed epsilon coefficient. -/
theorem kernelCotangent_d (v : LinearMap.ker (L.stablePsi D)) (b : Sₘ) :
    L.kernelCotangent D m hm v (IdentityDifferential.d Sₘ εₘ b)=
      (L.kernelDualCoordinates D m v b).snd :=
  kernelCotangentFunctional_d εₘ (L.kernelDualCoordinates D m v)
    (L.kernelDualCoordinates_fst D m hm v) b

/-- The forward map recovers the same kernel vector. -/
theorem kernelCotangent_rightInverse (v : LinearMap.ker (L.stablePsi D)) :
    L.cotangentKernelMap D m hm (L.kernelCotangent D m hm v)=v := by
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  apply Subtype.ext
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  change b.repr (L.cotangentTensorMap D m hm (L.kernelCotangent D m hm v)) j=
    b.repr v.val j
  have hc : b.repr (L.cotangentTensorMap D m hm (L.kernelCotangent D m hm v)) j=
      L.kernelCotangent D m hm v (IdentityDifferential.d Sₘ εₘ
        (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))) :=
    L.cotangentTensorMap_coordinates D m hm _ j
  rw [hc,L.kernelCotangent_d D m hm]
  have h := AlgHom.congr_fun (L.kernelDualCoordinates_whole D m hm v)
    (L.wholeRhoEndCoordinate D j)
  have hj : L.kernelWholePoint D v (L.wholeRhoEndCoordinate D j)=
      b.repr v.val j • (DualNumber.eps : DualNumber A) :=
    L.kernelWholePoint_coordinate D v j
  change (L.kernelDualCoordinates D m v
    (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))).snd=_
  change L.kernelDualCoordinates D m v
    (L.smoothModelToWholeRhoCoordinateMap D m hm (L.wholeRhoEndCoordinate D j))=
      L.kernelWholePoint D v (L.wholeRhoEndCoordinate D j) at h
  rw [h,hj]
  change (b.repr v.val j)*(1:A)=b.repr v.val j
  exact mul_one _

/-- The matrix injection proves the OTHER inverse. -/
theorem kernelCotangent_leftInverse (ell : Mₘ →ₗ[A] A) :
    L.kernelCotangent D m hm (L.cotangentKernelMap D m hm ell)=ell := by
  apply L.cotangentKernelMap_injective D m hm
  exact L.kernelCotangent_rightInverse D m hm _

/-- The source cotangent dual maps bijectively to the same entire integral psi kernel. -/
theorem cotangentKernelMap_bijective :
    Function.Bijective (L.cotangentKernelMap D m hm) :=
  ⟨L.cotangentKernelMap_injective D m hm,
    fun v => ⟨L.kernelCotangent D m hm v,L.kernelCotangent_rightInverse D m hm v⟩⟩

/-- The same identity cotangent dual and psi kernel are A-linearly isomorphic. -/
def cotangentKernelEquiv : (Mₘ →ₗ[A] A) ≃ₗ[A] LinearMap.ker (L.stablePsi D) :=
  LinearEquiv.ofBijective (L.cotangentKernelMap D m hm)
    (L.cotangentKernelMap_bijective D m hm)

/-- The forward map remains the same cotangent coordinate map. -/
theorem cotangentKernelEquiv_apply (ell : Mₘ →ₗ[A] A) :
    L.cotangentKernelEquiv D m hm ell=L.cotangentKernelMap D m hm ell := rfl

/-- The inverse is the literal constructed epsilon-point cotangent functional. -/
theorem cotangentKernelEquiv_symm (v : LinearMap.ker (L.stablePsi D)) :
    (L.cotangentKernelEquiv D m hm).symm v=L.kernelCotangent D m hm v := by
  apply L.cotangentKernelMap_injective D m hm
  exact ((L.cotangentKernelEquiv D m hm).apply_symm_apply v).trans
    (L.kernelCotangent_rightInverse D m hm v).symm

/-- The JL maps isomorphically to the same integral psi kernel. -/
def integralExteriorKernelEquiv :
    L.integralExteriorLattice D ≃ₗ[A] LinearMap.ker (L.stablePsi D) :=
  (L.integralExteriorCotangentEquiv D m hm).trans (L.cotangentKernelEquiv D m hm)

/-- Every JL vector has its same full physical rho matrix in the kernel chart. -/
theorem integralExteriorKernelEquiv_matrix (z : L.integralExteriorLattice D) :
    ((L.integralExteriorKernelEquiv D m hm z).val.val.val).map (algebraMap A F)=
      L.exteriorLieMap z.val := by
  change (L.cotangentTensorMap D m hm
    (L.integralExteriorCotangentEquiv D m hm z)).val.val.map (algebraMap A F)=_
  rw [L.cotangentTensorMap_matrix D m hm]
  exact L.integralExteriorCotangentEquiv_matrix D m hm z

/-- The inverse kernel vector retains the same entire physical rho matrix. -/
theorem integralExteriorKernelEquiv_symm_matrix (v : LinearMap.ker (L.stablePsi D)) :
    L.exteriorLieMap ((L.integralExteriorKernelEquiv D m hm).symm v).val=
      v.val.val.val.map (algebraMap A F) := by
  have h := L.integralExteriorKernelEquiv_matrix D m hm
    ((L.integralExteriorKernelEquiv D m hm).symm v)
  rw [(L.integralExteriorKernelEquiv D m hm).apply_symm_apply] at h
  exact h.symm

end LocalDensityMass.BasedLattice
