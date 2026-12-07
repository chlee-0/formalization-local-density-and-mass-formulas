import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineGaExtensionPolynomial

/-! unit-normalized scheme section of an affine Ga extension.
No multiplication-preserving section or group-law splitting is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupSchemeSection
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
  {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  (f : E ⟶ H) [IsMonHom f] (s : H ⟶ E)

def unitConstant : H ⟶ E := toUnit H ≫ η[H] ≫ s

def normalize : H ⟶ E := s * (unitConstant s)⁻¹

include f in
theorem unitConstant_projection (hs : s ≫ f = 𝟙 H) : unitConstant s ≫ f = 1 := by
  rw [unitConstant,Category.assoc,Category.assoc,hs,Category.comp_id,Hom.one_def]

theorem normalize_projection (hs : s ≫ f = 𝟙 H) : normalize s ≫ f = 𝟙 H := by
  rw [normalize,MonObj.mul_comp,GrpObj.inv_comp,hs,unitConstant_projection f s hs,inv_one,mul_one]

theorem normalize_unit : η[H] ≫ normalize s = η[E] := by
  have hc : η[H] ≫ unitConstant s = η[H] ≫ s := by
    rw [unitConstant,← Category.assoc]
    rw [show η[H] ≫ toUnit H = 𝟙 (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) from Subsingleton.elim _ _,
      Category.id_comp]
  rw [normalize,MonObj.comp_mul,GrpObj.comp_inv,hc,mul_inv_cancel,Hom.one_def]
  rw [show toUnit (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) = 𝟙 _ from Subsingleton.elim _ _,Category.id_comp]

end LocalDensityMass.GroupSchemeSection

namespace LocalDensityMass.AffineGaExtensionSection
open AffineEtaleReduction AffineGaExtensionDescent AffineGaExtensionPolynomial
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
local instance sectionGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [GrpObj (affine (A := k) R)] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) R S)]
  (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]
  (hk : IsPullback i (toUnit _) (projection (k := k) R S) η[affine (A := k) R])
  [Module.FaithfullyFlat R S]

/-- Zero-coordinate point of polynomial isomorphism. -/
def sectionCoordinates : S →ₐ[R] R :=
  (MvPolynomial.aeval fun _ : Unit => (0 : R)).comp (polynomialIso R S i hk).symm.toAlgHom

def rawSection : affine (A := k) R ⟶ affine (A := k) S :=
  affineMap ((sectionCoordinates R S i hk).restrictScalars k)

theorem rawSection_projection : rawSection R S i hk ≫ projection (k := k) R S = 𝟙 _ := by
  rw [rawSection,projection,← affineMap_comp]
  have he : ((sectionCoordinates R S i hk).restrictScalars k).comp (IsScalarTower.toAlgHom k R S) =
      AlgHom.id k R := by
    apply AlgHom.ext
    intro r
    exact (sectionCoordinates R S i hk).commutes r
  rw [he]
  apply Over.OverMorphism.ext
  exact Spec.map_id _

/-- Scheme section normalized at the group unit. -/
def schemeSection : affine (A := k) R ⟶ affine (A := k) S :=
  GroupSchemeSection.normalize (rawSection R S i hk)

theorem section_projection : schemeSection R S i hk ≫ projection (k := k) R S = 𝟙 _ :=
  GroupSchemeSection.normalize_projection _ _ (rawSection_projection R S i hk)

theorem section_unit : η[affine (A := k) R] ≫ schemeSection R S i hk = η[affine (A := k) S] :=
  GroupSchemeSection.normalize_unit _

end LocalDensityMass.AffineGaExtensionSection
