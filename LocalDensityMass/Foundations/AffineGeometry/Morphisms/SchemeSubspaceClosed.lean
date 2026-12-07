import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SchemeSubspaceCoefficients
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsBasic

/-! Closed subspace-stabilizer equations in G. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b) (W : Submodule k V)

/-- The entire ideal gives a closed scheme, without reduction. -/
abbrev subspaceClosedObject : Over (NaiveOrthogonal.Base (A := k)) :=
  affine (A := k) (coordinateRing G ⧸ subspaceIdeal G b r W)

def subspaceClosedInclusion : subspaceClosedObject G b r W ⟶ G :=
  affineMap (Ideal.Quotient.mkₐ k (subspaceIdeal G b r W)) ≫ (ComponentAffine.globalIso G).inv

theorem subspaceClosedInclusion_closed : IsClosedImmersion (subspaceClosedInclusion G b r W).left := by
  letI : IsClosedImmersion (affineMap (Ideal.Quotient.mkₐ k (subspaceIdeal G b r W))).left :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  letI : IsClosedImmersion (ComponentAffine.globalIso G).inv.left := by
    change IsClosedImmersion G.left.isoSpec.inv
    infer_instance
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Closed zero locus on same G, not a topology certificate. -/
def subspaceClosedSet : Set G.left := (ComponentAffine.globalIso G).hom.left ⁻¹'
  PrimeSpectrum.zeroLocus (subspaceIdeal G b r W : Set (coordinateRing G))

theorem subspaceClosedSet_isClosed : IsClosed (subspaceClosedSet G b r W) :=
  (PrimeSpectrum.isClosed_zeroLocus _).preimage (ComponentAffine.globalIso G).hom.left.continuous

/-- Both whole-subspace inclusions are exactly equality under a linear equivalence. -/
theorem linearEquiv_subspace_map_eq_iff (A : V ≃ₗ[k] V) :
    W.map A.toLinearMap = W ↔
      (∀ v ∈ W, A v ∈ W) ∧ (∀ v ∈ W, A.symm v ∈ W) := by
  constructor
  · intro h
    constructor
    · intro v hv
      have he : A v ∈ W.map A.toLinearMap := ⟨v,hv,rfl⟩
      rwa [h] at he
    · intro v hv
      have he : v ∈ W.map A.toLinearMap := h.symm ▸ hv
      obtain ⟨w,hw,he⟩ := he
      have he' : A.symm v = w := by rw [← he]; exact A.symm_apply_apply w
      rwa [he']
  · rintro ⟨hf,hi⟩
    apply le_antisymm
    · rintro v ⟨w,hw,rfl⟩
      exact hf w hw
    · intro v hv
      exact ⟨A.symm v,hi v hv,A.apply_symm_apply v⟩

/-- The inverse field operator is the same inverse linear equivalence. -/
theorem fieldAction_symm_apply (p : affine (A := k) k ⟶ G) (v : V) :
    (fieldAction G b r p).symm v = fieldAction G b r p⁻¹ v := rfl

theorem fieldAction_apply (p : affine (A := k) k ⟶ G) (v : V) :
    fieldAction G b r p v = fieldOperators G b r p v := rfl

/-- Whole ideal equations give exactly the whole-eigenspace stabilizer. -/
theorem subspaceIdeal_field_map_iff (p : affine (A := k) k ⟶ G) :
    subspaceIdeal G b r W ≤ RingHom.ker
      (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔
      W.map (fieldAction G b r p).toLinearMap = W := by
  rw [linearEquiv_subspace_map_eq_iff]
  simpa only [fieldAction_symm_apply,fieldAction_apply] using subspaceIdeal_field_iff G b r W p

/-- Rational points retain the full Gamma prime kernel. -/
theorem fieldPoint_global_prime (p : affine (A := k) k ⟶ G) :
    (p ≫ (ComponentAffine.globalIso G).hom).left (IsLocalRing.closedPoint k) =
      GeometricImagePoint.prime (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)) := by
  conv_lhs => rw [← affineMap_coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)]
  rw [show IsLocalRing.closedPoint k = GeometricImagePoint.prime (AlgHom.id k k) from Subsingleton.elim _ _]
  rfl

/-- Membership in the closed subset is the same stabilizer. -/
theorem subspaceClosedSet_point_iff (p : affine (A := k) k ⟶ G) :
    p.left (IsLocalRing.closedPoint k) ∈ subspaceClosedSet G b r W ↔
      W.map (fieldAction G b r p).toLinearMap = W := by
  change (p ≫ (ComponentAffine.globalIso G).hom).left (IsLocalRing.closedPoint k) ∈
    PrimeSpectrum.zeroLocus (subspaceIdeal G b r W : Set (coordinateRing G)) ↔ _
  rw [fieldPoint_global_prime]
  change subspaceIdeal G b r W ≤ RingHom.ker
    (coordinates (coordinateRing G) (p ≫ (ComponentAffine.globalIso G).hom)).toRingHom ↔ _
  exact subspaceIdeal_field_map_iff G b r W p
end LocalDensityMass.SchemeLinear
