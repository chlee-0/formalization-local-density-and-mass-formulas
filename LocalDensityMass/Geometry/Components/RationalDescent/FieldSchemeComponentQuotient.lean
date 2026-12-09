import LocalDensityMass.Geometry.Components.RationalDescent.FieldComponentQuotient
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalCoordinates
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite

/-! Same component quotient after every field extension has unique
factors to arbitrary finite-etale group SCHEMES. Finite affineness,
whole global coordinates and retained group operations supply the transport. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] Over.cartesianMonoidalCategory
local instance fieldSchemeResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance fieldSchemeTargetCommRing : CommRing (L.componentFieldAlgebra D m K) :=
  L.componentFieldCommRing D m K
local instance fieldSchemeSourceCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance fieldSchemeTargetAlgebra : Algebra K (L.componentFieldAlgebra D m K) :=
  L.componentFieldAlgebraAlgebra D m K
local instance fieldSchemeSourceAlgebra : Algebra K (L.residueFieldAlgebra D m K) :=
  L.residueFieldAlgebraAlgebra D m K

/-- Same target object after the base-field change. -/
abbrev fieldComponentObject := AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)
abbrev fieldResidueObject := AffineEtaleReduction.affine (A := K) (L.residueFieldAlgebra D m K)

/-- Comparison of same objects, with coordinates and group map. -/
def fieldComponentMap : L.fieldResidueObject D m K ⟶ L.fieldComponentObject D m K :=
  AffineEtaleReduction.affineMap (A := K) (T := L.componentFieldAlgebra D m K)
    (U := L.residueFieldAlgebra D m K) (L.fieldComponentCoordinateMap D m K)

/-- All affine group-scheme maps factor uniquely after every field change. -/
theorem fieldFiniteEtale_affineGroupHom_existsUnique (T : Type u)
    [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
    [GrpObj (AffineEtaleReduction.affine (A := K) T)]
    (χ : L.fieldResidueObject D m K ⟶ AffineEtaleReduction.affine (A := K) T)
    (hχ : letI := L.residueFieldGroup D m K
      IsMonHom χ) :
    letI := L.residueFieldGroup D m K
    letI := L.componentFieldGroup D m K
    ∃! f : L.fieldComponentObject D m K ⟶ AffineEtaleReduction.affine (A := K) T,
      L.fieldComponentMap D m K ≫ f = χ ∧ IsMonHom f := by
  letI := L.residueFieldGroup D m K
  letI := L.componentFieldGroup D m K
  let φ := AffineEtaleReduction.coordinates (A := K) T χ
  have hφ : IsMonHom (AffineEtaleReduction.affineMap (A := K) (T := T)
      (U := L.residueFieldAlgebra D m K) φ) := by
    rw [AffineEtaleReduction.affineMap_coordinates]
    exact hχ
  let ψ := L.fieldFiniteEtaleFactor D m K T φ
  refine ⟨AffineEtaleReduction.affineMap (A := K) (T := T)
    (U := L.componentFieldAlgebra D m K) ψ, ⟨?_, L.fieldFiniteEtaleFactorIsMonHom D m K T φ hφ⟩, ?_⟩
  · change AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m K) ≫
      AffineEtaleReduction.affineMap ψ = χ
    have hd := AffineEtaleReduction.affineMap_comp (A := K)
      (T := T) (U := L.componentFieldAlgebra D m K)
      (V := L.residueFieldAlgebra D m K) ψ (L.fieldComponentCoordinateMap D m K)
    have he := congrArg (fun z : T →ₐ[K] L.residueFieldAlgebra D m K =>
      AffineEtaleReduction.affineMap z) (L.fieldFiniteEtaleFactor_comp D m K T φ)
    exact hd.symm.trans (he.trans (AffineEtaleReduction.affineMap_coordinates T χ))
  · intro f hf
    apply (AffineEtaleReduction.coordinatesEquiv (A := K) (R := T)
      (T := L.componentFieldAlgebra D m K)).injective
    change AffineEtaleReduction.coordinates (A := K) T f =
      AffineEtaleReduction.coordinates (A := K) T (AffineEtaleReduction.affineMap ψ)
    rw [AffineEtaleReduction.coordinates_affineMap]
    have hc := congrArg (AffineEtaleReduction.coordinates (A := K) T) hf.1
    change AffineEtaleReduction.coordinates T
      (AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m K) ≫ f) = _ at hc
    have hd := (AffineEtaleReduction.coordinates_comp T
      (L.fieldComponentCoordinateMap D m K) f).symm.trans hc
    apply AlgHom.ext
    intro t
    apply L.fieldComponentCoordinateMap_injective D m K
    exact (AlgHom.congr_fun hd t).trans
      (AlgHom.congr_fun (L.fieldFiniteEtaleFactor_comp D m K T φ) t).symm

/-- Same Π formation is universal for every finite-etale group scheme over
every field K/kappa. Ordinary finite structure and exact all-affine-open etaleness
are target properties. No affine/field-change/quotient/model certificate. -/
theorem fieldFiniteEtaleScheme_groupHom_existsUnique
    (E : Over (Spec (CommRingCat.of K))) [IsFinite E.hom] [GrpObj E]
    (hE : ∀ {U : (Spec (CommRingCat.of K)).Opens} (_ : IsAffineOpen U)
      {V : E.left.Opens} (_ : IsAffineOpen V) (e : V ≤ E.hom ⁻¹ᵁ U),
      (E.hom.appLE U V e).hom.Etale)
    (χ : L.fieldResidueObject D m K ⟶ E)
    (hχ : letI := L.residueFieldGroup D m K
      IsMonHom χ) :
    letI := L.residueFieldGroup D m K
    letI := L.componentFieldGroup D m K
    ∃! f : L.fieldComponentObject D m K ⟶ E,
      L.fieldComponentMap D m K ≫ f = χ ∧ IsMonHom f := by
  letI := L.residueFieldGroup D m K
  letI := L.componentFieldGroup D m K
  letI : IsAffine E.left := ComponentAffine.finiteScheme_isAffine E
  letI : Module.Finite K (NaiveOrthogonal.globalRing E) := ComponentAffine.finiteScheme_globalFinite E
  letI : Algebra.Etale K (NaiveOrthogonal.globalRing E) := ComponentAffine.scheme_globalEtale E hE
  let e := ComponentAffine.globalIso E
  letI := GrpObj.ofIso e
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := inferInstance
  letI : IsMonHom χ := hχ
  obtain ⟨f, hf, hu⟩ := L.fieldFiniteEtale_affineGroupHom_existsUnique D m K
    (NaiveOrthogonal.globalRing E) (χ ≫ e.hom) inferInstance
  letI : IsMonHom f := hf.2
  refine ⟨f ≫ e.inv, ⟨?_, inferInstance⟩, ?_⟩
  · rw [← Category.assoc, hf.1, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro g hg
    have hg' : L.fieldComponentMap D m K ≫ (g ≫ e.hom) = χ ≫ e.hom := by
      rw [← Category.assoc, hg.1]
    letI : IsMonHom g := hg.2
    have hgf := hu (g ≫ e.hom) ⟨hg', inferInstance⟩
    calc
      g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      _ = f ≫ e.inv := by rw [hgf]

end LocalDensityMass.BasedLattice
