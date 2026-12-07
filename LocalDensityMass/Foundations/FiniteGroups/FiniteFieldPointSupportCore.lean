import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Foundations.FiniteGroups.FiniteAlgebraHom

/-! Every algebraic-field point of a finite-type affine scheme over a
finite field has ONE finite coefficient field, retaining all coefficient values. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.FiniteFieldPointSupport
variable {k : Type u} [Field k] [Fintype k]
  (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- The entire coefficient range is finite, not just a selected tuple. -/
theorem range_finite (f : R →ₐ[k] K) : Finite f.range := by
  letI : Algebra.FiniteType k f.range := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  letI : Algebra.IsIntegral k f.range := ⟨fun z =>
    (isIntegral_algHom_iff f.range.val Subtype.val_injective).mp (Algebra.IsIntegral.isIntegral z.val)⟩
  letI : Module.Finite k f.range := Algebra.IsIntegral.finite
  exact Module.finite_of_finite k

/-- Finite field supports the entire point and its old scalar map. -/
theorem finite_field_factor (f : R →ₐ[k] K) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra k E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[k] K, Function.Injective j ∧ ∃ q : R →ₐ[k] E,
        j.comp q = f ∧ ∀ r : R, j (q r) = f r := by
  classical
  let E := f.range
  letI : Finite E := range_finite R f
  letI : Fintype E := Fintype.ofFinite E
  letI : Field E := Fintype.fieldOfDomain E
  exact ⟨E,inferInstance,inferInstance,inferInstance,f.range.val,Subtype.val_injective,
    f.rangeRestrict,rfl,fun _ => rfl⟩
end LocalDensityMass.FiniteFieldPointSupport

namespace LocalDensityMass.AffineFiniteFieldPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [IsAffine G.left] [LocallyOfFiniteType G.hom]

omit [Fintype k] in
/-- True finite point set over every finite receiving algebra, including nonreduced tests. -/
theorem finite (T : Type u) [CommRing T] [Algebra k T] [Finite T] :
    Finite (AffineEtaleReduction.affine (A := k) T ⟶ G) := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType G
  letI : Finite (R →ₐ[k] T) := FiniteAffinePoints.finiteAlgebraHom k R T
  apply Finite.of_injective (fun p : AffineEtaleReduction.affine (A := k) T ⟶ G =>
    AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom))
  intro p q h
  have he := (AffineEtaleReduction.coordinatesEquiv R).injective h
  exact (cancel_mono (ComponentAffine.globalIso G).hom).mp he

variable {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- ONE finite field supports the entire scheme point, all coordinate
values and the exact scalar precomposition. -/
theorem factor (p : AffineEtaleReduction.affine (A := k) K ⟶ G) :
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra k E,
      letI := hE
      letI := hF
      letI := hA
      ∃ j : E →ₐ[k] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := k) E ⟶ G,
          AffineEtaleReduction.affineMap j ≫ q = p ∧
          ∀ r : NaiveOrthogonal.globalRing G,
            j (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
              (q ≫ (ComponentAffine.globalIso G).hom) r) =
                AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
                  (p ≫ (ComponentAffine.globalIso G).hom) r := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType G
  let f := AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso G).hom)
  obtain ⟨E,hE,hF,hA,h⟩ := FiniteFieldPointSupport.finite_field_factor R f
  letI := hE
  letI := hF
  letI := hA
  obtain ⟨j,hj,q,hq,hc⟩ := h
  let v := AffineEtaleReduction.affineMap q ≫ (ComponentAffine.globalIso G).inv
  refine ⟨E,hE,hF,hA,j,hj,v,?_,?_⟩
  · dsimp only [v]
    rw [← Category.assoc,← AffineEtaleReduction.affineMap_comp,hq]
    dsimp only [f]
    rw [AffineEtaleReduction.affineMap_coordinates,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · intro r
    dsimp only [v]
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,
      AffineEtaleReduction.coordinates_affineMap] using hc r

variable [GrpObj G]
/-- Scalar point precomposition is a group hom, retaining full point values. -/
def precompose {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (j : T →ₐ[k] U) : (AffineEtaleReduction.affine (A := k) T ⟶ G) →*
      (AffineEtaleReduction.affine (A := k) U ⟶ G) where
  toFun p := AffineEtaleReduction.affineMap j ≫ p
  map_one' := MonObj.comp_one _
  map_mul' _ _ := MonObj.comp_mul _ _ _

/-- Every algebraic-field point has finite order, via its finite
coefficient field and exact scalar group hom. No prime-exclusion is assumed. -/
theorem isOfFinOrder (p : AffineEtaleReduction.affine (A := k) K ⟶ G) : IsOfFinOrder p := by
  obtain ⟨E,hE,hF,hA,h⟩ := factor G p
  letI := hE
  letI := hF
  letI := hA
  obtain ⟨j,_,q,hq,_⟩ := h
  letI : Finite (AffineEtaleReduction.affine (A := k) E ⟶ G) := finite G E
  have h := (precompose G j).isOfFinOrder (isOfFinOrder_of_finite q)
  change IsOfFinOrder (AffineEtaleReduction.affineMap j ≫ q) at h
  rw [hq] at h
  exact h
end LocalDensityMass.AffineFiniteFieldPoints
