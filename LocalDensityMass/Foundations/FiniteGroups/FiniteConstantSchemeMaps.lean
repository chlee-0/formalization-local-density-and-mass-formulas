import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantGroupMap
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

/-! Entire affine scheme maps out of function schemes, constructed from
rational point families. No group law on the family is required. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.FiniteFunctionScheme
variable {k C : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left]
  (p : C → (AffineEtaleReduction.affine (A := k) k ⟶ G))

def familyCoordinates : NaiveOrthogonal.globalRing G →ₐ[k] (C → k) :=
  Pi.algHom k (fun _ => k) (fun c => AffineEtaleReduction.coordinates
    (NaiveOrthogonal.globalRing G) (p c ≫ (ComponentAffine.globalIso G).hom))

theorem familyCoordinates_value (r : NaiveOrthogonal.globalRing G) (c : C) :
    familyCoordinates G p r c = AffineEtaleReduction.coordinates
      (NaiveOrthogonal.globalRing G) (p c ≫ (ComponentAffine.globalIso G).hom) r := rfl

def familyMap : AffineEtaleReduction.affine (A := k) (C → k) ⟶ G :=
  AffineEtaleReduction.affineMap (familyCoordinates G p) ≫ (ComponentAffine.globalIso G).inv

theorem familyMap_evaluation (c : C) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c) ≫ familyMap G p = p c := by
  rw [familyMap,← Category.assoc,← AffineEtaleReduction.affineMap_comp]
  have h : (Pi.evalAlgHom k (fun _ => k) c).comp (familyCoordinates G p) =
      AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G) (p c ≫ (ComponentAffine.globalIso G).hom) := by
    apply AlgHom.ext
    intro r
    rfl
  rw [h,AffineEtaleReduction.affineMap_coordinates,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Whole function coordinates, rather than a field-point density premise,
prove the scheme section equation. -/
theorem familyMap_section (f : G ⟶ AffineEtaleReduction.affine (A := k) (C → k))
    (hp : ∀ c, p c ≫ f = AffineEtaleReduction.affineMap (Pi.evalAlgHom k (fun _ => k) c)) :
    familyMap G p ≫ f = 𝟙 _ := by
  apply FiniteFunctionGroup.maps_ext
  intro c
  rw [← Category.assoc,familyMap_evaluation,hp,Category.comp_id]
end LocalDensityMass.FiniteFunctionScheme
