import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelResidueScalars
import LocalDensityMass.Foundations.CommutativeAlgebra.FinsuppIdealResidue
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelResidueBasis

/-! Both module residue comparisons for the same lifted presentation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj Pointwise
namespace LocalDensityMass.AffineKernelCoordinates
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)]
local instance : Algebra B k := counitAlgebra (k := k) B
local instance : Algebra R (KernelRing (k := k) B R) := kernelAlgebra (k := k) B R
local instance : Algebra B (KernelRing (k := k) B R) := residueAlgebra (k := k) B R
local instance : IsScalarTower B R (KernelRing (k := k) B R) := residue_tower (k := k) B R
local instance : IsScalarTower k R (KernelRing (k := k) B R) :=
  IsScalarTower.of_algebraMap_eq' (by ext c; exact ((restriction (k := k) B R).commutes c).symm)

/-- Inclusion coordinates retain the R scalar action. -/
def kernelQuotientRelative : KernelRing (k := k) B R ≃ₐ[R] R ⧸ extended (k := k) B R where
  __ := (kernelQuotient (k := k) B R).toRingEquiv
  commutes' r := kernelQuotient_restriction (k := k) B R r

/-- The whole B-module residue is the Gamma of the whole kernel. -/
def originalResidue : (R ⧸ augmentation (k := k) B • (⊤ : Submodule B R)) ≃ₗ[B]
    KernelRing (k := k) B R :=
  Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map (augmentation (k := k) B)) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv B (extended (k := k) B R) ≪≫ₗ
      ((kernelQuotientRelative (k := k) B R).symm.toLinearEquiv.restrictScalars B)

theorem originalResidue_mk (r : R) :
    originalResidue (k := k) B R (Submodule.Quotient.mk r) = restriction (k := k) B R r := by
  apply (kernelQuotientRelative (k := k) B R).injective
  change kernelQuotientRelative (k := k) B R
    ((kernelQuotientRelative (k := k) B R).symm (Ideal.Quotient.mk _ r)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (kernelQuotient_restriction (k := k) B R r).symm

/-- The whole base-changed target quotient, retaining its R action. -/
def targetResidue : ((R ⊗[B] R) ⧸ extended (k := k) B R • (⊤ : Submodule R (R ⊗[B] R))) ≃ₗ[R]
    KernelRing (k := k) B R ⊗[k] KernelRing (k := k) B R :=
  TensorProduct.tensorQuotMapSMulEquivTensorQuot R R (augmentation (k := k) B) ≪≫ₗ
    (originalResidue (k := k) B R).baseChange B R _ _ ≪≫ₗ residualTensor (k := k) B R

theorem targetResidue_mk_tmul (r s : R) :
    targetResidue (k := k) B R (Submodule.Quotient.mk (r ⊗ₜ[B] s)) =
      restriction (k := k) B R r ⊗ₜ[k] restriction (k := k) B R s := by
  have hI (x : R) : (augmentation (k := k) B).quotMapEquivTensorQuot R
      (algebraMap R (R ⧸ (augmentation (k := k) B).map (algebraMap B R)) x) = x ⊗ₜ[B] (1 : B ⧸ augmentation (k := k) B) := rfl
  have hq (x : R) : TensorProduct.tensorQuotEquivQuotSMul R (augmentation (k := k) B)
      (x ⊗ₜ[B] (1 : B ⧸ augmentation (k := k) B)) = Submodule.Quotient.mk x := by
    simpa only [map_one, one_smul] using
      (TensorProduct.tensorQuotEquivQuotSMul_tmul_mk (augmentation (k := k) B) x (1 : B))
  change residualTensor (k := k) B R ((originalResidue (k := k) B R).baseChange B R _ _
    (TensorProduct.tensorQuotMapSMulEquivTensorQuot R R (augmentation (k := k) B)
      (Submodule.Quotient.mk (r ⊗ₜ[B] s)))) = _
  simp only [TensorProduct.tensorQuotMapSMulEquivTensorQuot, LinearEquiv.trans_apply,
    TensorProduct.tensorQuotEquivQuotSMul_symm_mk, TensorProduct.comm_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    Algebra.smul_def, mul_one, hI, TensorProduct.AlgebraTensorModule.assoc_tmul,
    LinearEquiv.baseChange_tmul, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk,
    one_smul, hq, originalResidue_mk, residualTensor_tmul]


/-- The whole coefficient quotient, with every coefficient retained. -/
def domainResidue :
    (((Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) →₀ R) ⧸
      extended (k := k) B R • (⊤ : Submodule R (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R))) ≃ₗ[R]
    ((Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) →₀ KernelRing (k := k) B R) :=
  FinsuppIdealResidue.equiv (extended (k := k) B R) ≪≫ₗ
    Finsupp.mapRange.linearEquiv (kernelQuotientRelative (k := k) B R).symm.toLinearEquiv

theorem domainResidue_mk_apply (v : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R)
    (i : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) :
    domainResidue (k := k) B R (Submodule.Quotient.mk v) i = restriction (k := k) B R (v i) := by
  change (kernelQuotientRelative (k := k) B R).symm (Ideal.Quotient.mk _ (v i)) = _
  apply (kernelQuotientRelative (k := k) B R).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (kernelQuotient_restriction (k := k) B R (v i)).symm

/-- The same lifts in the self-base-change. -/
def baseLift (i : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) : R ⊗[B] R :=
  1 ⊗ₜ[B] residueLift (k := k) B R i

def doubleBasis := (residueBasis (k := k) B R).baseChange (KernelRing (k := k) B R)

theorem domainResidue_mk_single (i : Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) (r : R) :
    domainResidue (k := k) B R (Submodule.Quotient.mk (Finsupp.single i r)) =
      Finsupp.single i (restriction (k := k) B R r) := by
  classical
  ext j
  rw [domainResidue_mk_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [Finsupp.single_apply, h, Ne.symm h]

/-- Both whole quotient comparisons identify the same reduced
presentation with the base-changed whole-kernel basis. -/
theorem presentation_residue_diagram
    (v : (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R) ⧸
      extended (k := k) B R • (⊤ : Submodule R (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R))) :
    targetResidue (k := k) B R
      (NilpotentSplitKernel.reduction (extended (k := k) B R)
        (Finsupp.linearCombination R (baseLift (k := k) B R)) v) =
      (doubleBasis (k := k) B R).repr.symm (domainResidue (k := k) B R v) := by
  let J := extended (k := k) B R
  let f := Finsupp.linearCombination R (baseLift (k := k) B R)
  have h : ((targetResidue (k := k) B R).toLinearMap.comp
      (J • (⊤ : Submodule R (R ⊗[B] R))).mkQ).comp f =
      (((doubleBasis (k := k) B R).repr.symm.toLinearMap).restrictScalars R).comp
        ((domainResidue (k := k) B R).toLinearMap.comp (J • (⊤ : Submodule R (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R))).mkQ) := by
    ext i
    simp [f, baseLift, targetResidue_mk_tmul, domainResidue_mk_single,
      residueLift_spec, doubleBasis]
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (J • (⊤ : Submodule R (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R) →₀ R))) v
  simp only [Submodule.mkQ_apply, NilpotentSplitKernel.reduction_mk]
  have hw := LinearMap.congr_fun h w
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_restrictScalars] using hw

/-- Whole residue injectivity is derived, without an input certificate. -/
theorem presentation_residue_injective : Function.Injective
    (NilpotentSplitKernel.reduction (extended (k := k) B R)
      (Finsupp.linearCombination R (baseLift (k := k) B R))) := by
  intro x y h
  apply (domainResidue (k := k) B R).injective
  apply (doubleBasis (k := k) B R).repr.symm.injective
  rw [← presentation_residue_diagram, ← presentation_residue_diagram, h]

/-- The nilpotent-case spanning generates the whole tensor. -/
theorem baseLift_spanning {n : ℕ} (hn : augmentation (k := k) B ^ n = ⊥) :
    Submodule.span R (Set.range (baseLift (k := k) B R)) = ⊤ := by
  let S := Submodule.span R (Set.range (baseLift (k := k) B R))
  have he : Submodule.span B (Set.range (residueLift (k := k) B R)) = ⊤ :=
    NilpotentSplitKernel.eq_top_of_sup_smul _ hn _ (residue_spanning (k := k) B R)
  have ht (b : R) : ∀ a : R, a ⊗ₜ[B] b ∈ S := by
    have hb : b ∈ Submodule.span B (Set.range (residueLift (k := k) B R)) := he ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro a
      simpa [baseLift, TensorProduct.smul_tmul', smul_eq_mul] using
        S.smul_mem a (Submodule.subset_span ⟨i, rfl⟩)
    | zero => intro a; simp
    | add x y hx hy ihx ihy => intro a; simpa [TensorProduct.tmul_add] using S.add_mem (ihx a) (ihy a)
    | smul c x hx ih => intro a; rw [← TensorProduct.smul_tmul]; exact ih (c • a)
  apply top_unique
  intro z hz
  clear hz
  change z ∈ S
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul a b => exact ht b a

/-- Tensor projectivity and whole residue injectivity give an R-basis of the same family in the nilpotent augmentation CASE. -/
theorem exists_baseLift_basis {n : ℕ} (hn : augmentation (k := k) B ^ n = ⊥) :
    ∃ b : Module.Basis (Module.Free.ChooseBasisIndex k (KernelRing (k := k) B R)) R (R ⊗[B] R),
      ∀ i, b i = baseLift (k := k) B R i := by
  letI := tensor_projective (k := k) B R
  have hJ : extended (k := k) B R ^ n = ⊥ := by
    rw [extended, ← Ideal.map_pow, hn, Ideal.map_bot]
  apply NilpotentSplitKernel.exists_basis_lifting _ hJ
  · rw [baseLift_spanning (k := k) B R hn, top_sup_eq]
  · exact presentation_residue_injective (k := k) B R

end LocalDensityMass.AffineKernelCoordinates
