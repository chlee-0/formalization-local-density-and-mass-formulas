import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroPoints
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroCobar
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation

/-! Evaluation of the adjoint coaction by the second coordinate of conjugation. -/

open scoped TensorProduct
open WithConv TauCeti.Bialgebra TrivSqZeroExt

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

universe u v
variable {K : Type u} {H : Type v} [CommRing K] [CommRing H] [HopfAlgebra K H]
  {D : Type*} [CommRing D] [Algebra K D]

local notation "LieDual" => Module.Dual K (CotangentSpace K H)

/-- Contract a universal conjugation coordinate against an ordinary point and a scalar
cotangent functional. -/
def adjointContract (g : Points K H D) (d : LieDual) : H ⊗[K] H →ₗ[K] D :=
  (TensorProduct.rid K D).toLinearMap.comp
    (TensorProduct.map g.ofConv.toLinearMap (d.comp (cotangentMap K H)))

@[simp] theorem adjointContract_tmul (g : Points K H D) (d : LieDual) (x y : H) :
    adjointContract g d (x ⊗ₜ[K] y) = d (cotangentMap K H y) • g.ofConv x := rfl

private theorem adjointDerivation_contract [Module.Finite K (CotangentSpace K H)]
    [Module.Projective K (CotangentSpace K H)]
    (g : Points K H D) (d : LieDual) (r : H) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H D
      (Derivation.adDerivation D (Derivation.pointInCounitAlgebra D g)
        (Derivation.tangentScalarExtensionEquiv (1 ⊗ₜ[K] d)) r) =
      adjointContract g d (TauCeti.HopfAlgebra.conjugationAlgHom r) := by
  let E := TauCeti.Bialgebra.CounitAlgebra K H D
  let a := Derivation.pointInCounitAlgebra D g
  let δ : Derivation K H E := Derivation.tangentScalarExtensionEquiv (1 ⊗ₜ[K] d)
  let p := (TauCeti.derivationMulEquivTangentKer K H D (Multiplicative.ofAdd δ)).val
  let q := AlgHom.mapValue (inlAlgHom K E E) a
  have h := Derivation.snd_conjugate_tangentPoint (B := D) δ a r
  change snd ((q * p * q⁻¹).ofConv r) = Derivation.adDerivation D a δ r at h
  change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H D
    (Derivation.adDerivation D a δ r) = _
  rw [← h, ← AlgHom.congr_fun
    (TauCeti.HopfAlgebra.productMap_comp_conjugationAlgHom q p) r, AlgHom.comp_apply]
  let e := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H D
  let S : TrivSqZeroExt E E →ₗ[K] D := e.toLinearMap.comp ((sndHom E E).restrictScalars K)
  change S (Algebra.TensorProduct.productMap q.ofConv p.ofConv
    (TauCeti.HopfAlgebra.conjugationAlgHom r)) = _
  induction TauCeti.HopfAlgebra.conjugationAlgHom (R := K) (H := H) r
      using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    have hq : q.ofConv x = inl (a.ofConv x) := rfl
    have hp : snd (R := E) (p.ofConv y) = δ y :=
      TauCeti.derivationMulEquivTangentKer_apply_snd (R := K) (A := H) (B := D)
        (Multiplicative.ofAdd δ) y
    rw [Algebra.TensorProduct.productMap_apply_tmul, hq]
    change e (snd (inl (a.ofConv x) * p.ofConv y)) = _
    rw [snd_mul, fst_inl, snd_inl, smul_zero, add_zero, hp]
    change e (a.ofConv x * δ y) = _
    have hx : e (a.ofConv x) = g.ofConv x :=
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply K H D _).trans
        (Derivation.pointInCounitAlgebra_apply D g x)
    have hy : e (δ y) = algebraMap K D (d (cotangentMap K H y)) := by
      change e (Derivation.tangentScalarExtensionEquiv (R := K) (A := H) (B := D)
        (1 ⊗ₜ[K] d) y) = _
      rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, one_mul]
    rw [map_mul, hx, hy, adjointContract_tmul, Algebra.smul_def, mul_comm]

/-- Contract the Lie factor of the adjoint coaction at a cotangent class. -/
def evaluateLieFactor (p : CotangentSpace K H) : LieDual ⊗[K] H →ₗ[K] H :=
  (TensorProduct.lid K H).toLinearMap.comp
    (TensorProduct.map (LinearMap.applyₗ p) LinearMap.id)

@[simp] theorem evaluateLieFactor_tmul (p : CotangentSpace K H) (d : LieDual) (z : H) :
    evaluateLieFactor p (d ⊗ₜ[K] z) = d p • z := rfl

private theorem evaluateLieFactor_universal [Module.Finite K (CotangentSpace K H)]
    [Module.Projective K (CotangentSpace K H)]
    (t : ULift.{max u v} H ⊗[K] LieDual) (r : H) :
    evaluateLieFactor (cotangentMap K H r)
      (TensorProduct.comm K H LieDual
        (TensorProduct.map (ULift.algEquiv (R := K)).toLinearMap LinearMap.id t)) =
      (ULift.algEquiv (R := K))
        (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H (ULift.{max u v} H)
          (Derivation.tangentScalarExtensionEquiv t r)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Derivation.zero_apply]
  | add x y hx hy => simp only [map_add, Derivation.add_apply, hx, hy]
  | tmul a d =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.comm_tmul,
      AlgEquiv.toLinearMap_apply, evaluateLieFactor_tmul,
      Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, map_mul, AlgEquiv.commutes]
    rw [Algebra.smul_def, mul_comm]

/-- The adjoint coaction evaluates by differentiating the universal inner conjugation
in its second argument. -/
theorem adjointCoaction_coordinate [Module.Finite K (CotangentSpace K H)]
    [Module.Projective K (CotangentSpace K H)] (d : LieDual) (r : H) :
    evaluateLieFactor (cotangentMap K H r) ((Derivation.adjointComodule (R := K) (H := H)).coact d) =
      adjointContract (toConv (AlgHom.id K H)) d (TauCeti.HopfAlgebra.conjugationAlgHom r) := by
  let U := ULift.{max u v} H
  let u : U ≃ₐ[K] H := ULift.algEquiv
  let g : Points K H U := toConv u.symm.toAlgHom
  rw [Derivation.adjointComodule_coact_apply, Derivation.adjointPointRepresentation_action,
    evaluateLieFactor_universal]
  change u (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H U
    (Derivation.tangentScalarExtensionEquiv
      ((Derivation.adjointAction (CommAlgCat.of K U) g).val (1 ⊗ₜ[K] d)) r)) = _
  rw [Derivation.tangentScalarExtensionEquiv_adjointAction, adjointDerivation_contract]
  induction TauCeti.HopfAlgebra.conjugationAlgHom (R := K) (H := H) r
      using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [adjointContract_tmul, g, ofConv_toConv, AlgEquiv.coe_algHom, map_smul,
      AlgEquiv.apply_symm_apply, AlgHom.id_apply]

end
end LocalDensityMass.Foundations.ConradB35
