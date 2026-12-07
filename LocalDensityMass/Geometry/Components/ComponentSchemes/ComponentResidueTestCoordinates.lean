import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentPointHom

/-! Whole projections and scalar-test coordinates of source
pullback points. No comparison or group-operation certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ScalarFiber
universe u
variable {B T U : Scheme.{u}}
attribute [local instance] Over.cartesianMonoidalCategory

/-- The TWO point pullbacks retain the full first projection. -/
theorem residueTestPointsMulEquiv_fst (d : T ⟶ B) (d' : U ⟶ B)
    (G : Over B) [GrpObj G] (X : Over T) (H : Over T)
    (e : (Over.pullback d).obj G ≅ H)
    (eX : Over.mk d' ≅ Over.mk (X.hom ≫ d)) (p : X ⟶ H) :
    letI := GrpObj.ofIso e
    (residueTestPointsMulEquiv d d' G X H e eX p).left ≫ pullback.fst G.hom d' =
      eX.hom.left ≫ p.left ≫ e.inv.left ≫ pullback.fst G.hom d := by
  letI := GrpObj.ofIso e
  change pullback.lift (eX.hom.left ≫ (p.left ≫ e.inv.left ≫ pullback.fst G.hom d)) (𝟙 U) _ ≫
    pullback.fst G.hom d' = _
  exact pullback.lift_fst _ _ _


end LocalDensityMass.ScalarFiber
namespace LocalDensityMass.ComponentAffine
universe u
variable {A K R : Type u} [CommRing A] [Field K] [CommRing R]
  [Algebra A R] [Algebra A K]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Entire first-projection coordinates agree with the carrier values. -/
theorem tensorPoint_carrier
    (p : 𝟙_ (Over (Spec (.of K))) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj
        (AffineEtaleReduction.affine (A := A) R)) (r : R) :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    fieldPointCoordinates (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := A) R K).hom)
      (r ⊗ₜ[A] 1) =
        AffineEtaleReduction.coordinates R
          (ScalarFiber.pointToBase (Spec.map (CommRingCat.ofHom (algebraMap A K)))
            (AffineEtaleReduction.affine (A := A) R) p) r := by
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  let φ := fieldPointCoordinates (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := A) R K).hom)
  let ψ := AffineEtaleReduction.coordinates R
    (ScalarFiber.pointToBase (Spec.map (CommRingCat.ofHom (algebraMap A K)))
      (AffineEtaleReduction.affine (A := A) R) p)
  have h : CommRingCat.ofHom (φ.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom) =
      CommRingCat.ofHom ψ.toRingHom := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, fieldPointCoordinates_spec]
    change (p.left ≫ (pullbackSpecIso A R K).hom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[A] K)) =
        Spec.map (Spec.preimage (p.left ≫ pullback.fst _ _))
    rw [Category.assoc, pullbackSpecIso_hom_fst, Spec.map_preimage]
    rfl
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of K => f r) h

/-- All geometric tensor coefficients retain the carrier and field factors. -/
theorem tensorPoint_tmul
    (p : 𝟙_ (Over (Spec (.of K))) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj
        (AffineEtaleReduction.affine (A := A) R)) (r : R) (a : K) :
    letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
    fieldPointCoordinates (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := A) R K).hom)
      (r ⊗ₜ[A] a) =
        AffineEtaleReduction.coordinates R
          (ScalarFiber.pointToBase (Spec.map (CommRingCat.ofHom (algebraMap A K)))
            (AffineEtaleReduction.affine (A := A) R) p) r * a := by
  letI : Algebra K (R ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  let φ := fieldPointCoordinates (p ≫ (GroupFiberNeighborhood.tensorOverIso (A := A) R K).hom)
  have ht : r ⊗ₜ[A] a = (r ⊗ₜ[A] 1) * algebraMap K (R ⊗[A] K) a := by
    change r ⊗ₜ[A] a = (r ⊗ₜ[A] 1) * (1 ⊗ₜ[A] a)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ht, map_mul, φ.commutes]
  change φ (r ⊗ₜ[A] 1) * a = _
  rw [tensorPoint_carrier]

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.ComponentAffine
universe u
variable {A k R : Type u} [CommRing A] [Field k] [CommRing R]
  [Algebra A k] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Same residue tensor-Spec iso with factor order. -/
def residueTensorIso :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A k)))).obj
      (AffineEtaleReduction.affine (A := A) R) ≅
        AffineEtaleReduction.affine (A := k) (k ⊗[A] R) := by
  letI : Algebra k (R ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
  exact (GroupFiberNeighborhood.tensorOverIso (A := A) R k).trans
    (algebraIso (Algebra.TensorProduct.commRight A k R))

/-- Entire inverse iso and first projection are the carrier inclusion. -/
theorem residueTensorIso_inv_fst :
    (residueTensorIso (A := A) (k := k) (R := R)).inv.left ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[A] k ⊗[A] R).toRingHom) := by
  letI : Algebra k (R ⊗[A] k) := Algebra.TensorProduct.rightAlgebra
  change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.commRight A k R).symm.toRingHom) ≫
    (pullbackSpecIso A R k).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro r
  rfl

end LocalDensityMass.ComponentAffine

namespace LocalDensityMass.ComponentAffine
universe u
variable {k B S T : Type u} [CommRing k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T]

/-- Spec postcomposition retains the entire ordinary affine coordinates. -/
theorem coordinates_postcompose (p : AffineEtaleReduction.affine (A := k) T ⟶
    AffineEtaleReduction.affine (A := k) S) (f : B →ₐ[k] S) :
    AffineEtaleReduction.coordinates B (p ≫ AffineEtaleReduction.affineMap f) =
      (AffineEtaleReduction.coordinates S p).comp f := by
  apply (AffineEtaleReduction.coordinatesEquiv (A := k) (R := B) (T := T)).symm.injective
  change AffineEtaleReduction.affineMap (AffineEtaleReduction.coordinates B
    (p ≫ AffineEtaleReduction.affineMap f)) =
      AffineEtaleReduction.affineMap ((AffineEtaleReduction.coordinates S p).comp f)
  rw [AffineEtaleReduction.affineMap_coordinates, AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.affineMap_coordinates]

end LocalDensityMass.ComponentAffine
