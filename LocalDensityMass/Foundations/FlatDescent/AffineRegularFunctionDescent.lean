import LocalDensityMass.Foundations.FlatDescent.FaithfulTensorEqualizer
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

/-! Whole regular-function descent for an affine faithfully flat map.
The only compatibility is equality on its entire scheme kernel pair. No
pointwise-surjectivity,field,reducedness or descended function certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.AffineRegularFunctionDescent
open AffineEtaleReduction
universe u
variable {k : Type u} [CommRing k]

/-- The Gamma-Spec unit is the identity on whole coordinates. -/
theorem globalIso_coordinates (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] :
    NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) E
      (ComponentAffine.globalIso E).hom = AlgHom.id k (NaiveOrthogonal.globalRing E) := by
  apply AlgHom.ext
  intro a
  have h : NaiveOrthogonal.globalHomEquiv E.left (NaiveOrthogonal.globalRing E)
      (ComponentAffine.globalIso E).hom.left = 𝟙 _ := by
    rw [NaiveOrthogonal.globalHomEquiv_eq]
    change (Scheme.ΓSpecIso _).inv ≫ E.left.toSpecΓ.appTop = 𝟙 _
    rw [Scheme.toSpecΓ_appTop,Iso.inv_hom_id]
  exact congrArg (fun f : NaiveOrthogonal.globalRing E ⟶ NaiveOrthogonal.globalRing E => f a) h

variable {E : Over (NaiveOrthogonal.Base (A := k))} [IsAffine E.left]
  (R : Type u) [CommRing R] [Algebra k R] (f : E ⟶ affine (A := k) R)

theorem expression : f = (ComponentAffine.globalIso E).hom ≫
    affineMap (NaiveOrthogonal.affineOverHomEquiv R E f) := by
  apply (NaiveOrthogonal.affineOverHomEquiv R E).injective
  rw [ComponentAffine.coordinates_spec_comp,globalIso_coordinates,AlgHom.id_comp]

variable (g : E ⟶ AdditiveGroupScheme.object k)
  (hff : (NaiveOrthogonal.affineOverHomEquiv R E f).toRingHom.FaithfullyFlat)
  (hrel : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E),
    p ≫ f = q ≫ f → p ≫ g = q ≫ g)

include hff hrel in
/-- The universal tensor pair gives a preimage of the entire coordinate. -/
theorem coordinate_preimage : ∃ r : R,
    NaiveOrthogonal.affineOverHomEquiv R E f r =
      NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) E g
        (AdditiveGroupScheme.coordinate k) := by
  let S := NaiveOrthogonal.globalRing E
  let α := NaiveOrthogonal.affineOverHomEquiv R E f
  let β := NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) E g
  letI : Algebra R S := α.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq (fun a => (α.commutes a).symm)
  letI : Module.FaithfullyFlat R S := hff
  let T := S ⊗[R] S
  let l : S →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[k] T := (Algebra.TensorProduct.includeRight : S →ₐ[R] T).restrictScalars k
  let p := affineMap l ≫ (ComponentAffine.globalIso E).inv
  let q := affineMap r ≫ (ComponentAffine.globalIso E).inv
  have comp (B : Type u) [CommRing B] [Algebra k B] (v : E ⟶ affine (A := k) B)
      (a : S →ₐ[k] T) :
      (affineMap a ≫ (ComponentAffine.globalIso E).inv) ≫ v =
        affineMap (a.comp (NaiveOrthogonal.affineOverHomEquiv B E v)) := by
    conv_lhs => rw [expression B v]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← affineMap_comp]
  have hlr : l.comp α = r.comp α := by
    ext c
    exact FaithfulAffineEqualizer.tensor_eq c
  have hpq : p ≫ f = q ≫ f := by rw [comp,comp,hlr]
  have he := hrel (affine (A := k) T) p q hpq
  rw [comp,comp] at he
  have hc : l.comp β = r.comp β := by
    simpa only [coordinates_affineMap] using congrArg (coordinates (AdditiveGroupScheme.Ring k)) he
  apply FaithfulAffineEqualizer.exists_preimage (β (AdditiveGroupScheme.coordinate k))
  exact AlgHom.congr_fun hc (AdditiveGroupScheme.coordinate k)

include hff hrel in
/-- An regular factor is constructed from FF and the proved whole relation. -/
theorem exists_factor : ∃ d : affine (A := k) R ⟶ AdditiveGroupScheme.object k, f ≫ d = g := by
  obtain ⟨r,hr⟩ := coordinate_preimage R f g hff hrel
  refine ⟨AffinePrimitiveAdditiveMap.map R r,?_⟩
  apply (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) E).injective
  rw [AffinePrimitiveAdditiveMap.map,ComponentAffine.coordinates_spec_comp]
  apply MvPolynomial.algHom_ext
  rintro ⟨i⟩
  cases i
  simpa [AffinePrimitiveAdditiveMap.coordinateMap,AdditiveGroupScheme.coordinate] using hr
end LocalDensityMass.AffineRegularFunctionDescent

namespace LocalDensityMass.AffineRegularFunctionDescent
open AffineEtaleReduction
universe u
variable {k : Type u} [CommRing k]
  {E H : Over (NaiveOrthogonal.Base (A := k))} [IsAffine E.left] [IsAffine H.left]
  (f : E ⟶ H) (g : E ⟶ AdditiveGroupScheme.object k)

/-- Both Gamma-Spec inverses recover the same affine target. -/
theorem scheme_exists_factor
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat)
    (hrel : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E),
      p ≫ f = q ≫ f → p ≫ g = q ≫ g) :
    ∃ d : H ⟶ AdditiveGroupScheme.object k, f ≫ d = g := by
  have hc : NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing H) E
      (f ≫ (ComponentAffine.globalIso H).hom) = NaiveOrthogonal.globalPullback f := by
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,globalIso_coordinates,AlgHom.comp_id]
  have hff' : (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing H) E
      (f ≫ (ComponentAffine.globalIso H).hom)).toRingHom.FaithfullyFlat := by rw [hc];exact hff
  obtain ⟨d,hd⟩ := exists_factor (NaiveOrthogonal.globalRing H)
    (f ≫ (ComponentAffine.globalIso H).hom) g hff' (fun X p q h => by
      apply hrel X p q
      apply (cancel_mono (ComponentAffine.globalIso H).hom).mp
      simpa only [Category.assoc] using h)
  exact ⟨(ComponentAffine.globalIso H).hom ≫ d,by simpa only [Category.assoc] using hd⟩
end LocalDensityMass.AffineRegularFunctionDescent
