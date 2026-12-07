import LocalDensityMass.Geometry.Residual.ResidualSchemeSurjectivity
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentAffineFieldBaseChange

/-! Field tensor flatness reflects through a linear scalar retraction.
The retraction is only linear. No multiplicative scalar retraction is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FieldTensorFlat
universe u
variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
variable {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
variable (φ : B →ₐ[k] S)
local instance rightB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightS : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

def inclusion :
    letI : Algebra B S := φ.toAlgebra
    S →ₗ[B] S ⊗[k] K := by
  letI : Algebra B S := φ.toAlgebra
  exact { toFun := fun s => s ⊗ₜ[k] 1
          map_add' := fun x y => TensorProduct.add_tmul x y 1
          map_smul' := fun b s => by simp only [TensorProduct.smul_tmul',RingHom.id_apply] }

def contraction (ell : K →ₗ[k] k) :
    letI : Algebra B S := φ.toAlgebra
    S ⊗[k] K →ₗ[B] S := by
  letI : Algebra B S := φ.toAlgebra
  let r : S ⊗[k] K →ₗ[k] S :=
    (TensorProduct.rid k S).toLinearMap.comp (TensorProduct.map (LinearMap.id) ell)
  refine { toFun := r, map_add' := r.map_add, map_smul' := ?_ }
  intro b z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul s a =>
    rw [TensorProduct.smul_tmul']
    change ell a • (b • s) = b • (ell a • s)
    exact smul_comm _ _ _

theorem contraction_tmul (ell : K →ₗ[k] k) (s : S) (a : K) :
    contraction K φ ell (s ⊗ₜ[k] a) = ell a • s := rfl

theorem contraction_inclusion (ell : K →ₗ[k] k) (hell : ell 1 = 1) :
    letI : Algebra B S := φ.toAlgebra
    (contraction K φ ell).comp (inclusion K φ) = LinearMap.id := by
  letI : Algebra B S := φ.toAlgebra
  ext s
  change ell 1 • s = s
  rw [hell,one_smul]

/-- Flatness of the true receiving coefficient map gives flatness.
No field-degree, finite source module or ring retraction premise is needed. -/
theorem reflects_flat :
    letI : Algebra B S := φ.toAlgebra
    letI : Algebra (B ⊗[k] K) (S ⊗[k] K) := (ComponentAffineField.coordinateMap K φ).toAlgebra
    Module.Flat (B ⊗[k] K) (S ⊗[k] K) → Module.Flat B S := by
  letI : Algebra B S := φ.toAlgebra
  letI : Algebra (B ⊗[k] K) (S ⊗[k] K) := (ComponentAffineField.coordinateMap K φ).toAlgebra
  intro h
  letI := h
  letI : IsScalarTower B (B ⊗[k] K) (S ⊗[k] K) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[k] K) (A := S ⊗[k] K) fun b => rfl
  letI : Module.Flat B (S ⊗[k] K) := Module.Flat.trans B (B ⊗[k] K) (S ⊗[k] K)
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one k (show (1 : K) ≠ 0 from one_ne_zero)
  exact Module.Flat.of_retract (inclusion K φ) (contraction K φ ell)
    (contraction_inclusion K φ ell hell)

end LocalDensityMass.FieldTensorFlat
