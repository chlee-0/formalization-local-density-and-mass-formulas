import LocalDensityMass.Geometry.Components.OddComponents.TwistGaloisDescent
import Mathlib.RingTheory.TensorProduct.Maps

/-! Base change of the fixed algebra using the quadratic descent
coordinates. The split fixed inclusion applies to reduction modulo the
maximal ideal. -/

noncomputable section
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

variable {A C K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  [CommRing C] [Algebra A C] [CommRing K] [Algebra A K]
  (τ : A) [Algebra (TwistRing τ) C] [IsScalarTower A (TwistRing τ) C]
  (δ : IsUnit (twistDelta τ)) (ι : C →ₐ[A] C)
  (hsemi : ∀ b : TwistRing τ, ι (algebraMap (TwistRing τ) C b) =
    algebraMap (TwistRing τ) C (twistSigma τ b))
  (hinv : ∀ c, ι (ι c) = c)

/-- The constant coordinate in the checked decomposition. -/
private def twistFixedProjection : C →ₗ[A] twistFixed ι where
  toFun c := ⟨twistDescentX τ δ ι c,
    (mem_twistFixed ι _).mpr (twistDescentX_fixed τ δ ι hsemi hinv c)⟩
  map_add' x y := by
    apply Subtype.ext
    change twistDescentX τ δ ι (x + y) = twistDescentX τ δ ι x + twistDescentX τ δ ι y
    simp only [twistDescentX, twistDescentY, map_add]
    ring
  map_smul' a x := by
    apply Subtype.ext
    change twistDescentX τ δ ι (a • x) = a • twistDescentX τ δ ι x
    simp only [Algebra.smul_def, twistDescentX, twistDescentY, map_mul, ι.commutes]
    ring

private theorem twistFixedProjection_left :
    (twistFixedProjection τ δ ι hsemi hinv).comp (twistFixed ι).val.toLinearMap =
      LinearMap.id := by
  ext s
  change twistDescentX τ δ ι (s : C) = (s : C)
  rw [twistDescentX, twistDescentY, (mem_twistFixed ι _).mp s.property,
    sub_self, mul_zero, mul_zero, sub_zero]

private theorem twistFixedProjection_complement :
    (twistFixed ι).val.toLinearMap.comp (twistFixedProjection τ δ ι hsemi hinv) =
      LinearMap.id -
        (LinearMap.mul A C (algebraMap (TwistRing τ) C (theta τ) *
          algebraMap (TwistRing τ) C (↑δ.unit⁻¹ : TwistRing τ))).comp
          (LinearMap.id - ι.toLinearMap) := by
  ext c
  change twistDescentX τ δ ι c =
    c - (algebraMap (TwistRing τ) C (theta τ) *
      algebraMap (TwistRing τ) C (↑δ.unit⁻¹ : TwistRing τ)) * (c - ι c)
  rw [twistDescentX, twistDescentY, mul_assoc]

private theorem twistBaseChange_leftTensor {R S : Type*}
    [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] (f : R →ₐ[A] S)
    (x : K ⊗[A] R) :
    Algebra.TensorProduct.map (AlgHom.id K K) f x = f.toLinearMap.lTensor K x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a r => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

local notation "action" => Algebra.TensorProduct.map (AlgHom.id K K) ι
local notation "inclusion" =>
  Algebra.TensorProduct.map (AlgHom.id K K) (Subalgebra.val (twistFixed ι))
local notation "fixed" =>
  AlgHom.equalizer action (AlgHom.id K (K ⊗[A] C))

/-- The fixed inclusion after scalar change. -/
def twistFixedBaseChangeMap : K ⊗[A] twistFixed ι →ₐ[K] fixed :=
  AlgHom.codRestrict inclusion (fixed) (by
    intro z
    apply (AlgHom.mem_equalizer action (AlgHom.id K (K ⊗[A] C)) _).mpr
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a s =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change a ⊗ₜ[A] ι (s : C) = a ⊗ₜ[A] (s : C)
      exact congrArg (fun c : C => a ⊗ₜ[A] c) ((mem_twistFixed ι _).mp s.property)
    | add x y hx hy => simp only [map_add, hx, hy])

/-- The splitting survives arbitrary scalar change, including the residue
field of the dyadic base. -/
def twistFixedBaseChangeEquiv : (K ⊗[A] twistFixed ι) ≃ₐ[K] fixed := by
  let p := twistFixedProjection τ δ ι hsemi hinv
  refine AlgEquiv.ofBijective (twistFixedBaseChangeMap (K := K) ι) ⟨?_, ?_⟩
  · have hp (z : K ⊗[A] twistFixed ι) : p.lTensor K (inclusion z) = z := by
      rw [twistBaseChange_leftTensor, ← LinearMap.lTensor_comp_apply,
        show p.comp (twistFixed ι).val.toLinearMap = LinearMap.id from
          twistFixedProjection_left τ δ ι hsemi hinv, LinearMap.lTensor_id_apply]
    intro x y hxy
    exact (hp x).symm.trans
      ((congrArg (fun z : fixed => p.lTensor K (z : K ⊗[A] C)) hxy).trans (hp y))
  · intro z
    have hz : action (z : K ⊗[A] C) = z := (AlgHom.mem_equalizer action (AlgHom.id K (K ⊗[A] C)) _).mp z.property
    have hd : ((LinearMap.id - ι.toLinearMap).lTensor K) (z : K ⊗[A] C) = 0 := by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_id_apply,
        ← twistBaseChange_leftTensor, hz, sub_self]
    refine ⟨p.lTensor K (z : K ⊗[A] C), Subtype.ext ?_⟩
    change inclusion (p.lTensor K (z : K ⊗[A] C)) = (z : K ⊗[A] C)
    rw [twistBaseChange_leftTensor, ← LinearMap.lTensor_comp_apply,
      show (twistFixed ι).val.toLinearMap.comp p = _ from
        twistFixedProjection_complement τ δ ι hsemi hinv,
      LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_id_apply,
      LinearMap.lTensor_comp_apply, hd, map_zero, sub_zero]

end LocalDensityMass.BasedLattice
