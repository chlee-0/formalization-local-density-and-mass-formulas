import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Entire source operation equations from field-point coordinates and
true scalar recovery, followed by categorical operation reflection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.ComponentAffine
universe u
variable {k K B S C : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
  [Fintype C] [DecidableEq C]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (AffineEtaleReduction.affine (A := k) S)]

/-- Entire inverse diagram follows from field-point inverse coordinates.
The receiving ring may be nonreduced; scalar recovery supplies detection. -/
theorem coinverse_of_fieldPoints (e : K ⊗[k] B ≃ₐ[K] (C → K))
    (θ : B →ₐ[k] S) (s : B →ₐ[k] B)
    (h : ∀ p : AffineEtaleReduction.affine (A := k) K ⟶ AffineEtaleReduction.affine (A := k) S,
      (AffineEtaleReduction.coordinates S p⁻¹).comp θ =
        ((AffineEtaleReduction.coordinates S p).comp θ).comp s) :
    (AffineEtaleReduction.coinverse (A := k) S).comp θ = θ.comp s := by
  apply ComponentGeometricPoint.descended_maps_ext e
  intro φ
  have hp := h (AffineEtaleReduction.affineMap φ)
  rw [AffineEtaleReduction.coordinates_inv, AffineEtaleReduction.coordinates_affineMap] at hp
  simpa only [AlgHom.comp_assoc] using hp

/-- Entire product diagram is reflected from all field-point products,
including field tests of the full tensor square. -/
theorem comultiplication_of_fieldPoints (e : K ⊗[k] B ≃ₐ[K] (C → K))
    (θ : B →ₐ[k] S) (δ : B →ₐ[k] B ⊗[k] B)
    (h : ∀ p q : AffineEtaleReduction.affine (A := k) K ⟶ AffineEtaleReduction.affine (A := k) S,
      (AffineEtaleReduction.coordinates S (p*q)).comp θ =
        (Algebra.TensorProduct.productMap ((AffineEtaleReduction.coordinates S p).comp θ)
          ((AffineEtaleReduction.coordinates S q).comp θ)).comp δ) :
    (AffineEtaleReduction.comultiplication (A := k) S).comp θ =
      (Algebra.TensorProduct.map θ θ).comp δ := by
  letI : Algebra.FiniteType k (S ⊗[k] S) :=
    Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  apply ComponentGeometricPoint.descended_maps_ext e
  intro φ
  let f : S →ₐ[k] K := φ.comp Algebra.TensorProduct.includeLeft
  let g : S →ₐ[k] K := φ.comp Algebra.TensorProduct.includeRight
  have hp := h (AffineEtaleReduction.affineMap f) (AffineEtaleReduction.affineMap g)
  rw [AffineEtaleReduction.coordinates_mul, AffineEtaleReduction.coordinates_affineMap,
    AffineEtaleReduction.coordinates_affineMap] at hp
  have hpair : Algebra.TensorProduct.productMap f g = φ := by
    rw [← ComponentAlgebra.productMap_postcompose, productMap_inclusions, AlgHom.comp_id]
  change ((Algebra.TensorProduct.productMap f g).comp
    (AffineEtaleReduction.comultiplication (A := k) S)).comp θ =
      (Algebra.TensorProduct.productMap (f.comp θ) (g.comp θ)).comp δ at hp
  rw [hpair, productMap_map, hpair] at hp
  simpa only [AlgHom.comp_assoc] using hp

end LocalDensityMass.ComponentAffine



namespace LocalDensityMass.ComponentAffine
universe u
variable {k B S : Type u} [CommRing k] [CommRing B] [CommRing S]
  [Algebra k B] [Algebra k S]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire extracted inverse coordinates give the exact scheme diagram. -/
theorem inverse_from_coordinates [GrpObj (AffineEtaleReduction.affine (A := k) S)]
    [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    (θ : B →ₐ[k] S) (s : B →ₐ[k] B)
    (hι : (ι[AffineEtaleReduction.affine (A := k) B]).left = Spec.map (CommRingCat.ofHom s.toRingHom))
    (hs : (AffineEtaleReduction.coinverse (A := k) S).comp θ = θ.comp s) :
    ι[AffineEtaleReduction.affine (A := k) S] ≫ AffineEtaleReduction.affineMap θ =
      AffineEtaleReduction.affineMap θ ≫ ι[AffineEtaleReduction.affine (A := k) B] := by
  apply Over.OverMorphism.ext
  change (ι[AffineEtaleReduction.affine (A := k) S]).left ≫ Spec.map (CommRingCat.ofHom θ.toRingHom) =
    Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ (ι[AffineEtaleReduction.affine (A := k) B]).left
  rw [extracted_coinverse (B := S), hι, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom)) hs

end LocalDensityMass.ComponentAffine
