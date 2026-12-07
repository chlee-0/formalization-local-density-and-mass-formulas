import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterProduct
import LocalDensityMass.Foundations.Representations.FiniteCharacterProduct
import LocalDensityMass.Foundations.Representations.IdentityCentralCharacterTermination

/-! Whole finite character intersections inside same E their
closed group geometry and feed the first-image extension producer. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance generationCharacterProductAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance generationCharacterProductAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance generationCharacterProductAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance characterProductGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance characterProductAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance characterProductFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance characterProductComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance characterProductGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- The same E supplies a finite Ga-product group mono and
its entire polynomial coordinate map. Closedness/surjectivity and
coordinate generation are not assumed or concluded by this theorem. -/
theorem identityCentral_exists_finite_character_product_mono :
    ∃ cs : List (WholeCharacterIntersection.Character (L.identityCentralElementaryObject D m hm)),
      (letI := ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ cs.length);
        IsMonHom (FiniteCharacterProduct.map cs)) ∧
      Mono (FiniteCharacterProduct.map cs) ∧
      NaiveOrthogonal.affineOverHomEquiv (FiniteAdditiveProductCoordinates.Ring κ cs.length)
        (L.identityCentralElementaryObject D m hm)
        (FiniteCharacterProduct.map cs ≫ (FiniteAdditiveProductCoordinates.iso κ cs.length).hom) =
        FiniteCharacterProduct.coordinates cs := by
  exact AffineCenter.central_exists_finite_character_product_mono (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)
end LocalDensityMass.BasedLattice
