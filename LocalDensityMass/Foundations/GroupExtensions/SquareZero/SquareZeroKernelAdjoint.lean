import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroAdjointCoordinate
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelPowers
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelNaturality
import Mathlib.Tactic.Abel

/-! The action on the square-zero kernel factors through the special-fibre adjoint action. -/

open scoped TensorProduct
open WithConv TauCeti.Bialgebra

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C D : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing C] [Algebra A C] [CommRing D] [Algebra A D]
  (J : Ideal A) [Algebra.Smooth A R]

local notation "K" => A ⧸ J
local notation "V" => SquareZeroCoefficient J R
local notation "P" => CotangentSpace K (Fibre J R)

/-- Evaluate the first cobar face on two maps of affine tests. -/
def coactionPullback (f₀ : Fibre J R →ₐc[K] Fibre J B)
    (a : Fibre J B →ₐ[K] Fibre J D) (b : Fibre J C →ₐ[K] Fibre J D) :
    KernelCochain (R := R) (C := C) J →ₗ[K] KernelCochain (R := R) (C := D) J :=
  (Algebra.TensorProduct.productMap a b).toLinearMap.lTensor V ∘ₗ
    (TensorProduct.assoc K V (Fibre J B) (Fibre J C)).toLinearMap ∘ₗ
    (coefficientComodule (J := J.Cotangent) f₀).coact.rTensor (Fibre J C)

private def idealCoefficient (j : J.Cotangent) (c : Fibre J D) :
    Fibre J D →ₗ[K] IdealOnFibre (C := D) J :=
  (TensorProduct.mk K J.Cotangent (Fibre J D) j).comp (LinearMap.mulLeft K c)

/-- On a pure Lie coefficient the ideal factor has trivial coaction. -/
private theorem coefficientComodule_tmul (f₀ : Fibre J R →ₐc[K] Fibre J B)
    (d : Module.Dual K P) (j : J.Cotangent) :
    (coefficientComodule (J := J.Cotangent) f₀).coact (d ⊗ₜ[K] j) =
      TensorProduct.map ((TensorProduct.mk K (Module.Dual K P) J.Cotangent).flip j)
        f₀.toCoalgHom.toLinearMap
        ((Derivation.adjointComodule (R := K) (H := Fibre J R)).coact d) := by
  letI adj : TauCeti.Comodule K (Fibre J R) (Module.Dual K P) := Derivation.adjointComodule
  letI restricted : TauCeti.Comodule K (Fibre J B) (Module.Dual K P) :=
    TauCeti.Comodule.Corestrict f₀.toCoalgHom
  letI trivialIdeal : TauCeti.Comodule K (Fibre J B) J.Cotangent := TauCeti.Comodule.trivial
  change TauCeti.Comodule.tensorCoact (R := K) (C := Fibre J B) (d ⊗ₜ[K] j) = _
  have hre :
      restricted.coact d =
        TensorProduct.map LinearMap.id f₀.toCoalgHom.toLinearMap (adj.coact d) :=
    TauCeti.Comodule.corestrict_coact_apply f₀.toCoalgHom d
  have htr : trivialIdeal.coact j = j ⊗ₜ[K] (1 : Fibre J B) :=
    TauCeti.Comodule.trivial_coact_apply j
  rw [TauCeti.Comodule.tensorCoact_tmul, hre, htr]
  change TauCeti.Comodule.tensorCombine
      (TensorProduct.map LinearMap.id f₀.toCoalgHom.toLinearMap
        ((Derivation.adjointComodule (R := K) (H := Fibre J R)).coact d) ⊗ₜ[K]
          (j ⊗ₜ[K] (1 : Fibre J B))) = _
  induction (Derivation.adjointComodule (R := K) (H := Fibre J R)).coact d
      using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TauCeti.Comodule.tensorCombine_tmul_tmul,
      mul_one, LinearMap.flip_apply, TensorProduct.mk_apply]

variable (f₀ : Fibre J R →ₐc[K] Fibre J B)

private theorem coactionPullback_coordinate (f₀ : Fibre J R →ₐc[K] Fibre J B)
    (a : Fibre J B →ₐ[K] Fibre J D)
    (b : Fibre J C →ₐ[K] Fibre J D) (d : Module.Dual K P) (j : J.Cotangent)
    (c : Fibre J C) (p : P) :
    kernelCoordinates J
      (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := b) ((d ⊗ₜ[K] j) ⊗ₜ[K] c)) p =
      idealCoefficient J j (b c)
        (a (f₀ (evaluateLieFactor p
          ((Derivation.adjointComodule (R := K) (H := Fibre J R)).coact d)))) := by
  simp only [coactionPullback, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    coefficientComodule_tmul]
  induction (Derivation.adjointComodule (R := K) (H := Fibre J R)).coact d
      using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, BialgHom.toCoalgHom_apply,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.productMap_apply_tmul,
      kernelCoordinates_tmul, evaluateLieFactor_tmul, idealCoefficient, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, TensorProduct.mk_apply, ← TensorProduct.tmul_smul,
      map_smul]
    congr 1
    try simp only [Algebra.smul_def, AlgHom.commutes]
    ring

private theorem adjointContract_evaluate (g : Points K (Fibre J R) (Fibre J D))
    (d : Module.Dual K P) (t : Fibre J R ⊗[K] Fibre J R) :
    g.ofConv (adjointContract (toConv (AlgHom.id K (Fibre J R))) d t) =
      adjointContract g d t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [adjointContract_tmul, ofConv_toConv, AlgHom.id_apply, map_smul]

variable (hJ : J ^ 2 = ⊥) [Module.Flat A D]

private theorem kernelAdjoint_pure (g : Points A R D) (d : Module.Dual K P)
    (j : J.Cotangent) (c : Fibre J D) (r : R) :
    (g * (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
      ((d ⊗ₜ[K] j) ⊗ₜ[K] c))).val * g⁻¹).ofConv r =
      (1 : Points A R D).ofConv r +
        (flatIdealFibreEquiv J hJ (idealCoefficient J j c
          (adjointContract (reduceFibrePoint J g) d (TauCeti.HopfAlgebra.conjugationAlgHom
            (reduceAlg J r)))) : D) := by
  let p := (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd ((d ⊗ₜ[K] j) ⊗ₜ[K] c))).val
  have h := TauCeti.HopfAlgebra.productMap_comp_conjugationAlgHom g (1 : Points A R D)
  rw [mul_one, mul_inv_cancel] at h
  rw [← AlgHom.congr_fun (TauCeti.HopfAlgebra.productMap_comp_conjugationAlgHom g p) r,
    ← AlgHom.congr_fun h r]
  simp only [AlgHom.comp_apply, ← conjugation_reduceAlg J]
  induction TauCeti.HopfAlgebra.conjugationAlgHom (R := A) (H := R) r
      using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]
    abel
  | tmul x y =>
    simp only [Algebra.TensorProduct.productMap_apply_tmul, p, fibreKernelTensorEquiv_apply,
      kernelCoordinates_tmul, fibreTensorEquiv_reduce_tmul, adjointContract_tmul,
      reduceFibrePoint_ofConv, fibreAlgMap_reduce, idealCoefficient, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, TensorProduct.mk_apply, map_smul, mul_add]
    rw [← flatIdealFibreEquiv_smul J hJ (g.ofConv x)]
    congr 1
    apply congrArg (fun v : IdealOnFibre (C := D) J => (flatIdealFibreEquiv J hJ v : D))
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, ← TensorProduct.tmul_smul]
    congr 1
    let s := d (cotangentMap K (Fibre J R) (reduceAlg J y))
    let a := reduceAlg J (g.ofConv x)
    calc
      a * s • c = s • (a * c) := mul_smul_comm s a c
      _ = s • (c * a) := congrArg (fun t : Fibre J D => s • t) (mul_comm a c)

variable [Module.Flat A C]

private theorem coactionPullback_pure_conjugation (f₀ : Fibre J R →ₐc[K] Fibre J B)
    (hJ : J ^ 2 = ⊥) (a : Fibre J B →ₐ[K] Fibre J D)
    (b : C →ₐ[A] D) (g : Points A R D)
    (hg : (reduceFibrePoint J g).ofConv = a.comp f₀.toAlgHom)
    (d : Module.Dual K P) (j : J.Cotangent) (c : Fibre J C) :
    (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
      (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) ((d ⊗ₜ[K] j) ⊗ₜ[K] c)))).val =
      g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ
        (Multiplicative.ofAdd ((d ⊗ₜ[K] j) ⊗ₜ[K] c))).val * g⁻¹ := by
  rw [← fibreKernelTensorEquiv_natural J hJ b]
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
  apply ofConv_injective
  apply AlgHom.ext
  intro r
  rw [fibreKernelTensorEquiv_apply, coactionPullback_coordinate, kernelAdjoint_pure J hJ,
    adjointCoaction_coordinate, ← adjointContract_evaluate J (reduceFibrePoint J g) d,
    hg, AlgHom.comp_apply] <;> rfl

/-- Under the affine kernel comparison, the first coface is conjugation by any lift of
the point inducing the special-fibre adjoint action. -/
theorem coactionPullback_conjugation (f₀ : Fibre J R →ₐc[K] Fibre J B)
    (hJ : J ^ 2 = ⊥) (a : Fibre J B →ₐ[K] Fibre J D)
    (b : C →ₐ[A] D) (g : Points A R D)
    (hg : (reduceFibrePoint J g).ofConv = a.comp f₀.toAlgHom)
    (m : KernelCochain (R := R) (C := C) J) :
    (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
      (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) m))).val =
      g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd m)).val * g⁻¹ := by
  have hzero :
      (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) 0))).val =
          g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd 0)).val * g⁻¹ := by
    simp only [map_zero, _root_.ofAdd_zero, map_one, OneMemClass.coe_one, mul_one,
      mul_inv_cancel]
  have hadd (x y : KernelCochain (R := R) (C := C) J)
      (hx : (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) x))).val =
          g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd x)).val * g⁻¹)
      (hy : (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) y))).val =
          g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd y)).val * g⁻¹) :
      (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        (coactionPullback (J := J) (f₀ := f₀) (a := a) (b := fibreAlgMap J b) (x + y)))).val =
          g * AlgHom.mapValue b (fibreKernelTensorEquiv J hJ
            (Multiplicative.ofAdd (x + y))).val * g⁻¹ := by
    simp only [map_add, _root_.ofAdd_add, map_mul, MulMemClass.coe_mul, hx, hy,
      mul_assoc, inv_mul_cancel_left]
  induction m using TensorProduct.induction_on with
  | zero => exact hzero
  | add x y hx hy => exact hadd x y hx hy
  | tmul v c =>
    induction v using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.zero_tmul] using hzero
    | add x y hx hy =>
      rw [TensorProduct.add_tmul]
      exact hadd _ _ hx hy
    | tmul d j => exact coactionPullback_pure_conjugation J f₀ hJ a b g hg d j c

end
end LocalDensityMass.Foundations.ConradB35
