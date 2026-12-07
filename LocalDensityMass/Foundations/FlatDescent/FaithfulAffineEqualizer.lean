import LocalDensityMass.Foundations.AffineGeometry.Coordinates.InjectiveFieldCoordinates
import LocalDensityMass.Foundations.FlatDescent.FaithfulTensorEqualizer
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineAugmentationKernel

/-! The entire affine equalizer for a faithfully flat algebra, proved on the
quotient module. No finite type, reducedness or descent certificate is used. -/

noncomputable section
open scoped TensorProduct

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelRelation
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
  {G H J : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj G] [GrpObj H] [GrpObj J]
  (f : G ⟶ H) (g : G ⟶ J) [IsMonHom f] [IsMonHom g]

/-- Whole-test kernel containment gives containment of the entire fibre relation. -/
theorem relation
    (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      p ≫ f = 1 → p ≫ g = 1)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G)
    (hpq : p ≫ f = q ≫ f) : p ≫ g = q ≫ g := by
  have hf : (p⁻¹ * q) ≫ f = 1 := by
    change GroupSchemeKernel.pointHom f X (p⁻¹ * q) = 1
    rw [map_mul, map_inv]
    change (p ≫ f)⁻¹ * (q ≫ f) = 1
    rw [hpq, inv_mul_cancel]
  have hg := hker X (p⁻¹ * q) hf
  change GroupSchemeKernel.pointHom g X (p⁻¹ * q) = 1 at hg
  rw [map_mul, map_inv, inv_mul_eq_one] at hg
  exact hg
end LocalDensityMass.AffineKernelRelation

namespace LocalDensityMass.AffineKernelRelation
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k C B : Type u} [Field k] [CommRing C] [Algebra k C]
  [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left]
  [GrpObj (AffineEtaleReduction.affine (A := k) C)]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) C)
  (g : G ⟶ AffineEtaleReduction.affine (A := k) B)
  [IsMonHom f] [IsMonHom g]

/-- Whole kernel containment and faithful flatness give coefficient
preimages. The universal tensor test is unrestricted, including nonreduced rings. -/
theorem coefficient_preimage
    (hff : (NaiveOrthogonal.affineOverHomEquiv C G f).toRingHom.FaithfullyFlat)
    (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      p ≫ f = 1 → p ≫ g = 1) (b : B) :
    ∃ c : C, NaiveOrthogonal.affineOverHomEquiv C G f c =
      NaiveOrthogonal.affineOverHomEquiv B G g b := by
  let R := NaiveOrthogonal.globalRing G
  let φ : C →ₐ[k] R := NaiveOrthogonal.affineOverHomEquiv C G f
  let ψ : B →ₐ[k] R := NaiveOrthogonal.affineOverHomEquiv B G g
  letI : Algebra C R := φ.toRingHom.toAlgebra
  letI : IsScalarTower k C R := IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  letI : Module.FaithfullyFlat C R := hff
  let T := R ⊗[C] R
  let l : R →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[k] T := (Algebra.TensorProduct.includeRight : R →ₐ[C] T).restrictScalars k
  let p := AffineEtaleReduction.affineMap l ≫ (ComponentAffine.globalIso G).inv
  let q := AffineEtaleReduction.affineMap r ≫ (ComponentAffine.globalIso G).inv
  have hf (a : R →ₐ[k] T) :
      (AffineEtaleReduction.affineMap a ≫ (ComponentAffine.globalIso G).inv) ≫ f =
        AffineEtaleReduction.affineMap (a.comp φ) := by
    rw [AffineAugmentationKernel.expression f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← AffineEtaleReduction.affineMap_comp]
    rfl
  have hg (a : R →ₐ[k] T) :
      (AffineEtaleReduction.affineMap a ≫ (ComponentAffine.globalIso G).inv) ≫ g =
        AffineEtaleReduction.affineMap (a.comp ψ) := by
    rw [AffineAugmentationKernel.expression g]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← AffineEtaleReduction.affineMap_comp]
    rfl
  have hlr : l.comp φ = r.comp φ := by
    ext c
    exact FaithfulAffineEqualizer.tensor_eq c
  have hpq : p ≫ f = q ≫ f := by rw [hf, hf, hlr]
  have he := relation f g hker (AffineEtaleReduction.affine (A := k) T) p q hpq
  rw [hg, hg] at he
  have hc : l.comp ψ = r.comp ψ := by
    simpa only [AffineEtaleReduction.coordinates_affineMap] using
      congrArg (AffineEtaleReduction.coordinates B) he
  apply FaithfulAffineEqualizer.exists_preimage (ψ b)
  exact congrArg (fun a : B →ₐ[k] T => a b) hc
/-- Literal injective receiving coordinates turn the constructed preimages
into surjectivity of the intermediate coefficient inclusion. -/
theorem inclusion_surjective (i : C →ₐ[k] B)
    (j : B →ₐ[k] NaiveOrthogonal.globalRing G) (hj : Function.Injective j)
    (hf : NaiveOrthogonal.affineOverHomEquiv C G f = j.comp i)
    (hg : NaiveOrthogonal.affineOverHomEquiv B G g = j)
    (hff : (j.comp i).toRingHom.FaithfullyFlat)
    (hker : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      p ≫ f = 1 → p ≫ g = 1) : Function.Surjective i := by
  intro b
  have hff' : (NaiveOrthogonal.affineOverHomEquiv C G f).toRingHom.FaithfullyFlat := by
    rw [hf]
    exact hff
  obtain ⟨c,hc⟩ := coefficient_preimage f g hff' hker b
  rw [hf,hg] at hc
  exact ⟨c,hj hc⟩

end LocalDensityMass.AffineKernelRelation

namespace LocalDensityMass.FaithfulAffineEqualizer
open CategoryTheory AlgebraicGeometry
universe u
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [IsAffine G.left]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B)

/-- The coefficient FF property gives Flat and surjectivity of the
same affine-map, retaining its Gamma-Spec iso. -/
theorem flat_surjective_of_faithfullyFlat
    (hff : (NaiveOrthogonal.affineOverHomEquiv B G f).toRingHom.FaithfullyFlat) :
    Flat f.left ∧ Surjective f.left := by
  let φ := NaiveOrthogonal.affineOverHomEquiv B G f
  obtain ⟨hF,hS⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.toRingHom)).mpr hff
  letI : Flat (AffineEtaleReduction.affineMap φ).left := hF
  letI : Surjective (AffineEtaleReduction.affineMap φ).left := hS
  rw [AffineAugmentationKernel.expression f]
  change Flat ((ComponentAffine.globalIso G).hom.left ≫ (AffineEtaleReduction.affineMap φ).left) ∧
    Surjective ((ComponentAffine.globalIso G).hom.left ≫ (AffineEtaleReduction.affineMap φ).left)
  exact ⟨inferInstance, inferInstance⟩

/-- Whole receiving-field coordinates preserve faithful flatness. -/
theorem field_faithfullyFlat {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hff : φ.toRingHom.FaithfullyFlat)
    (K : Type u) [Field K] [Algebra k K] :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (ComponentAffineField.coordinateMap K φ).toRingHom.FaithfullyFlat := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (R ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨hF,hS⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.toRingHom)).mpr hff
  letI : Flat (AffineEtaleReduction.affineMap φ).left := hF
  letI : Surjective (AffineEtaleReduction.affineMap φ).left := hS
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (ComponentAffineField.coordinateMap K φ).toRingHom)).mp
    ⟨ComponentAffineField.coordinateMap_flat K φ, ComponentAffineField.coordinateMap_surjective K φ⟩
end LocalDensityMass.FaithfulAffineEqualizer

namespace LocalDensityMass.FaithfulAffineEqualizer
universe u
variable {k C B R : Type u} [CommRing k] [CommRing C] [CommRing B] [CommRing R]
  [Algebra k C] [Algebra k B] [Algebra k R]
/-- A bijective intermediate inclusion transports the whole FF coefficient map. -/
theorem of_bijective_intermediate (i : C →ₐ[k] B) (j : B →ₐ[k] R)
    (hi : Function.Bijective i) (hff : (j.comp i).toRingHom.FaithfullyFlat) :
    j.toRingHom.FaithfullyFlat := by
  let e := AlgEquiv.ofBijective i hi
  have he := RingHom.FaithfullyFlat.of_bijective (f := e.symm.toAlgHom.toRingHom) e.symm.bijective
  have hc := RingHom.FaithfullyFlat.stableUnderComposition
    e.symm.toAlgHom.toRingHom (j.comp i).toRingHom he hff
  convert hc using 1
  ext b
  change j b = j (e (e.symm b))
  rw [e.apply_symm_apply]
end LocalDensityMass.FaithfulAffineEqualizer

namespace LocalDensityMass.FaithfulAffineEqualizer
universe u
variable (k B : Type u) [Field k] [CommRing B] [Algebra k B]
/-- Ordinary finite generation supplies the affine scheme geometry. -/
theorem geometry (hft : Algebra.FiniteType k B) :
    IsAffine (AffineEtaleReduction.affine (A := k) B).left ∧
      LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) B).hom := by
  letI := hft
  refine ⟨inferInstanceAs (IsAffine (Spec _)), ?_⟩
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr hft

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
/-- Reduced finite-type GROUP geometry over a finite field gives Smoothness. -/
theorem smooth [Fintype k] [GrpObj (AffineEtaleReduction.affine (A := k) B)]
    (hft : Algebra.FiniteType k B) (hred : _root_.IsReduced B) :
    Smooth (AffineEtaleReduction.affine (A := k) B).hom := by
  letI := (geometry k B hft).1
  letI := (geometry k B hft).2
  letI := hred
  letI : IsReduced (AffineEtaleReduction.affine (A := k) B).left := inferInstanceAs (IsReduced (Spec _))
  exact FiniteFieldReducedGroupSmooth.smooth _
end LocalDensityMass.FaithfulAffineEqualizer
