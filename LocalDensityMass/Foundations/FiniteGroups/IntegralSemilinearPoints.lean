import LocalDensityMass.Foundations.FiniteGroups.SemilinearPointFamiliesCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldEquivalence

/-! Entire recovered coordinates of residue-rational points are fixed by every
base-field automorphism. No component detection or reducedness premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.IntegralSemilinearPoint
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k E R : Type u} [Field k] [Field E] [Algebra k E]
  [CommRing R] [Algebra k R]
local instance integralPointRightAlgebra : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
variable [GrpObj (AffineEtaleReduction.affine (A := k) R)]

/-- Literal first tensor projection retains every old point coefficient. -/
theorem extend_coordinates (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := k) R)) (r : R) :
    ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := E) p) (r ⊗ₜ[k] 1) =
      algebraMap k E (ComponentAffine.fieldPointCoordinates p r) := by
  have hv : CommRingCat.ofHom
      ((ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := E) p)).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] E)) =
    CommRingCat.ofHom ((algebraMap k E).comp (ComponentAffine.fieldPointCoordinates p).toRingHom) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] E) ≫
      CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := E) p)).toRingHom) =
      Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom ≫ CommRingCat.ofHom (algebraMap k E))
    rw [Spec.map_comp, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec,
      ComponentAffine.fieldPointCoordinates_spec]
    exact ComponentClassField.extendPoint_fst p
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of E => f r) hv

variable {S B : Type u} [CommRing S] [Algebra k S] [CommRing B] [Algebra E B]
local instance integralPointResidueRightAlgebra : Algebra E (S ⊗[k] E) := Algebra.TensorProduct.rightAlgebra

/-- Full tensor recovery reflects fixedness of a residue-rational point. -/
theorem fixed (α : S ⊗[k] E ≃ₐ[E] B) (τ : E ≃ₐ[k] E) (φ : B ≃+* B)
    (hφ : ∀ s a, φ (α (s ⊗ₜ[k] a)) = α (s ⊗ₜ[k] τ a))
    (p q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) B))
    (hpoint : ∀ b, ComponentAffine.fieldPointCoordinates q b =
      τ.symm (ComponentAffine.fieldPointCoordinates p (φ b)))
    (f : S →ₐ[k] k)
    (hp : ∀ s a, ComponentAffine.fieldPointCoordinates p (α (s ⊗ₜ[k] a)) = algebraMap k E (f s) * a) : q = p := by
  apply SemilinearPointFamily.points_ext
  intro b
  obtain ⟨z, rfl⟩ := α.surjective b
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    rw [hpoint, hφ, hp, hp, map_mul, τ.symm.commutes, AlgEquiv.symm_apply_apply]

end LocalDensityMass.IntegralSemilinearPoint
