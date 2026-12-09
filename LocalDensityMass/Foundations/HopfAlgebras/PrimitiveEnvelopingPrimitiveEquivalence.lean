import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingHopf
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingPrimitiveRecovery
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation

/-! The P(v) in Milne14.43--14.44, with both primitive modules. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.PrimitiveEnvelopingPrimitiveEquivalence
open PrimitiveFrobeniusCoordinates PrimitiveEnvelopingEvaluation
universe u
variable (k R : Type u) [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]
local instance envelopingHopf : HopfAlgebra k (CoordinateAlgebra k R) :=
  FrobeniusEnvelopingHopf.hopf k (Carrier k R) (frobenius k R)

/-- Entire coproduct triangle. No group comparison certificate. -/
theorem evaluation_comul :
    (Bialgebra.comulAlgHom k R).comp (evaluation k R) =
      (Algebra.TensorProduct.map (evaluation k R) (evaluation k R)).comp
        (Bialgebra.comulAlgHom k (CoordinateAlgebra k R)) := by
  apply FrobeniusEnvelopingAlgebra.hom_ext (k := k) (frobenius k R)
  intro r
  change (Bialgebra.comulAlgHom k R)
      (evaluation k R (FrobeniusEnvelopingAlgebra.generator k _ (frobenius k R) r)) =
    (Algebra.TensorProduct.map (evaluation k R) (evaluation k R))
      (FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R)
        (FrobeniusEnvelopingAlgebra.generator k _ (frobenius k R) r))
  rw [FrobeniusEnvelopingGroup.delta_generator,map_add,
    Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one,evaluation_generator]
  exact r.property.comul_eq_tmul_add_tmul

def primitiveGenerator : Carrier k R →ₗ[k] Carrier k (CoordinateAlgebra k R) :=
  (FrobeniusEnvelopingAlgebra.generator k (Carrier k R) (frobenius k R)).codRestrict _
    (fun r => (FrobeniusEnvelopingHopf.primitive_iff k _ _ _).mpr
      (FrobeniusEnvelopingGroup.delta_generator k _ _ r))

def primitiveEvaluation : Carrier k (CoordinateAlgebra k R) →ₗ[k] Carrier k R :=
  ((evaluation k R).toLinearMap.comp (Carrier k (CoordinateAlgebra k R)).subtype).codRestrict _
    (fun x => Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr (by
      have h := AlgHom.congr_fun (evaluation_comul k R) x.val
      change (Bialgebra.comulAlgHom k R) (evaluation k R x.val) =
        (Algebra.TensorProduct.map (evaluation k R) (evaluation k R))
          ((Bialgebra.comulAlgHom k (CoordinateAlgebra k R)) x.val) at h
      have hx : (Bialgebra.comulAlgHom k (CoordinateAlgebra k R)) x.val =
          1 ⊗ₜ[k] x.val + x.val ⊗ₜ[k] 1 := x.property.comul_eq_tmul_add_tmul
      have he : (Algebra.TensorProduct.map (evaluation k R) (evaluation k R))
          (1 ⊗ₜ[k] x.val + x.val ⊗ₜ[k] 1) =
          1 ⊗ₜ[k] evaluation k R x.val + evaluation k R x.val ⊗ₜ[k] 1 := by
        rw [map_add,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one]
      exact h.trans ((congrArg (Algebra.TensorProduct.map (evaluation k R) (evaluation k R)) hx).trans he)))

theorem primitiveEvaluation_generator (r : Carrier k R) :
    primitiveEvaluation k R (primitiveGenerator k R r) = r := by
  apply Subtype.ext
  exact evaluation_generator k R r

theorem primitiveGenerator_evaluation (x : Carrier k (CoordinateAlgebra k R)) :
    primitiveGenerator k R (primitiveEvaluation k R x) = x := by
  obtain ⟨r,hr⟩ := FrobeniusEnvelopingPrimitiveRecovery.exists_generator_of_primitive
    (k := k) (frobenius k R) (frobenius_smul k R) (x : CoordinateAlgebra k R)
      ((FrobeniusEnvelopingHopf.primitive_iff k (Carrier k R) (frobenius k R) x.val).mp x.property)
  apply Subtype.ext
  change FrobeniusEnvelopingAlgebra.generator k (Carrier k R) (frobenius k R)
    (primitiveEvaluation k R x) = x.val
  have he : primitiveEvaluation k R x = r := by
    apply Subtype.ext
    change evaluation k R x = r
    rw [← hr,evaluation_generator]
  rw [he,hr]

/-- Inverse equations give the canonical primitive equivalence, not a
full-algebra evaluation equivalence or a finite-generation claim. -/
def primitiveEquiv : Carrier k (CoordinateAlgebra k R) ≃ₗ[k] Carrier k R :=
  { primitiveEvaluation k R with
    invFun := primitiveGenerator k R
    left_inv := primitiveGenerator_evaluation k R
    right_inv := primitiveEvaluation_generator k R }

theorem primitiveEquiv_apply (x : Carrier k (CoordinateAlgebra k R)) :
    (primitiveEquiv k R x : R) = evaluation k R x := rfl

theorem primitiveEquiv_symm_apply (r : Carrier k R) :
    ((primitiveEquiv k R).symm r : CoordinateAlgebra k R) =
      FrobeniusEnvelopingAlgebra.generator k _ (frobenius k R) r := rfl

theorem primitiveEquiv_frobenius (x : Carrier k (CoordinateAlgebra k R)) :
    primitiveEquiv k R (frobenius k (CoordinateAlgebra k R) x) =
      frobenius k R (primitiveEquiv k R x) := by
  apply Subtype.ext
  change evaluation k R ((x : CoordinateAlgebra k R)^2) = (evaluation k R x)^2
  exact map_pow _ _ _

theorem primitive_eq_zero_of_evaluation (x : CoordinateAlgebra k R)
    (hx : FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R) x =
      1 ⊗ₜ[k] x + x ⊗ₜ[k] 1) (he : evaluation k R x = 0) : x = 0 := by
  let p : Carrier k (CoordinateAlgebra k R) :=
    ⟨x,(FrobeniusEnvelopingHopf.primitive_iff k _ _ x).mpr hx⟩
  have hp : primitiveEquiv k R p = 0 := Subtype.ext he
  have h := (primitiveEquiv k R).injective (hp.trans (map_zero _).symm)
  exact congrArg Subtype.val h

section CokernelCoordinates
variable (B : Type u) [CommRing B] [HopfAlgebra k B]
  (j : B →ₐ[k] CoordinateAlgebra k R)
  (hδ : (Bialgebra.comulAlgHom k (CoordinateAlgebra k R)).comp j =
    (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom k B))
  (hε : (evaluation k R).comp j = (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k B))

include hδ hε in
/-- Any coalgebra coordinate map killed by v kills every primitive.
This is the coordinate calculation behind the left-exact part of14.44. -/
theorem annihilated_map_primitive (b : Carrier k B) : j b = 0 := by
  apply primitive_eq_zero_of_evaluation k R (j b)
  · have h := AlgHom.congr_fun hδ b.val
    change FrobeniusEnvelopingGroup.delta k (Carrier k R) (frobenius k R) (j b.val) =
      (Algebra.TensorProduct.map j j) ((Bialgebra.comulAlgHom k B) b.val) at h
    have hb : (Bialgebra.comulAlgHom k B) b.val =
        1 ⊗ₜ[k] b.val + b.val ⊗ₜ[k] 1 := b.property.comul_eq_tmul_add_tmul
    rw [hb,map_add,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one] at h
    exact h
  · have h := AlgHom.congr_fun hε b.val
    change evaluation k R (j b.val) = (Algebra.ofId k R) ((Bialgebra.counitAlgHom k B) b.val) at h
    have hb : (Bialgebra.counitAlgHom k B) b.val = 0 := b.property.counit_eq_zero
    rw [hb,map_zero] at h
    exact h

include hδ hε in
/-- A quotient's injective coordinate map therefore reflects P(Q)=0.
The quotient construction/injection and full two triangles remain explicit. -/
theorem primitives_zero_of_injective (hj : Function.Injective j) (b : Carrier k B) : b = 0 := by
  apply Subtype.ext
  apply hj
  change j b.val = j (0 : B)
  exact (annihilated_map_primitive k R B j hδ hε b).trans (map_zero j).symm
end CokernelCoordinates
end LocalDensityMass.PrimitiveEnvelopingPrimitiveEquivalence
