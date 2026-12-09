import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReductionTopology
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Etale maps lift uniquely across the whole nilradical
quotient. No component, point-density or infinitesimal-lifting certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.EtaleReduction
variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B]

/-- Formal smoothness gives existence, formal unramifiedness uniqueness, and
noetherianity makes the whole nilradical nilpotent. -/
theorem coordinates_bijective [IsNoetherianRing R] [Algebra.Etale k B] :
    Function.Bijective ((Ideal.Quotient.mkₐ k (nilradical R)).comp :
      (B →ₐ[k] R) → (B →ₐ[k] R ⧸ nilradical R)) := by
  have hn := IsNoetherianRing.isNilpotent_nilradical R
  exact ⟨fun f g h => Algebra.FormallyUnramified.lift_unique _ hn f g h,
    fun g => Algebra.FormallySmooth.exists_lift _ hn g⟩

/-- Affine scheme restriction is bijective, with entire coordinates. -/
theorem affine_bijective [IsNoetherianRing R] [Algebra.Etale k B] :
    Function.Bijective (fun f : AffineEtaleReduction.affine (A := k) R ⟶
        AffineEtaleReduction.affine (A := k) B =>
      AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ k (nilradical R)) ≫ f) := by
  constructor
  · intro f g h
    apply (AffineEtaleReduction.coordinatesEquiv (A := k) (R := B) (T := R)).injective
    apply coordinates_bijective.injective
    change (Ideal.Quotient.mkₐ k (nilradical R)).comp (AffineEtaleReduction.coordinates B f) =
      (Ideal.Quotient.mkₐ k (nilradical R)).comp (AffineEtaleReduction.coordinates B g)
    have hc := congrArg (AffineEtaleReduction.coordinates B) h
    simpa only [AffineEtaleReduction.coordinates_comp,
      AffineEtaleReduction.coordinates_affineMap] using hc
  · intro g
    obtain ⟨f,hf⟩ := coordinates_bijective.surjective (AffineEtaleReduction.coordinates B g)
    refine ⟨AffineEtaleReduction.affineMap f,?_⟩
    change AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ k (nilradical R)) ≫
      AffineEtaleReduction.affineMap f = g
    rw [← AffineEtaleReduction.affineMap_comp,hf,AffineEtaleReduction.affineMap_coordinates]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- The Gamma nilradical quotient of an affine finite-type
source detects and extends all maps to any etale affine algebra. -/
theorem maps_bijective (B : Type u) [CommRing B] [Algebra k B] [Algebra.Etale k B] :
    Function.Bijective (fun f : E ⟶ AffineEtaleReduction.affine (A := k) B =>
      AffineGroupReduction.inclusion E ≫ f) := by
  letI : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  letI : IsNoetherianRing (NaiveOrthogonal.globalRing E) := Algebra.FiniteType.isNoetherianRing k _
  let e := ComponentAffine.globalIso E
  constructor
  · intro f g h
    have hc : AffineEtaleReduction.affineMap
        (Ideal.Quotient.mkₐ k (nilradical (NaiveOrthogonal.globalRing E))) ≫ (e.inv ≫ f) =
      AffineEtaleReduction.affineMap
        (Ideal.Quotient.mkₐ k (nilradical (NaiveOrthogonal.globalRing E))) ≫ (e.inv ≫ g) := by
      simpa only [AffineGroupReduction.inclusion,Category.assoc] using h
    have he := (affine_bijective (k := k) (R := NaiveOrthogonal.globalRing E) (B := B)).injective hc
    have he' := congrArg (fun z => e.hom ≫ z) he
    simpa only [← Category.assoc,e.hom_inv_id,Category.id_comp] using he'
  · intro g
    obtain ⟨f,hf⟩ := (affine_bijective (k := k) (R := NaiveOrthogonal.globalRing E) (B := B)).surjective g
    refine ⟨e.hom ≫ f,?_⟩
    change (AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ k
      (nilradical (NaiveOrthogonal.globalRing E))) ≫ e.inv) ≫ (e.hom ≫ f) = g
    rw [Category.assoc,e.inv_hom_id_assoc]
    exact hf

variable (T : Over (NaiveOrthogonal.Base (A := k))) [IsAffine T.left]
  [Algebra.Etale k (NaiveOrthogonal.globalRing T)]

/-- All maps to the affine etale target, with its base-map,
extend uniquely. No chosen coordinate model or extension is received. -/
theorem scheme_maps_bijective : Function.Bijective (fun f : E ⟶ T =>
    AffineGroupReduction.inclusion E ≫ f) := by
  let e := ComponentAffine.globalIso T
  constructor
  · intro f g h
    apply (cancel_mono e.hom).mp
    apply (maps_bijective E (NaiveOrthogonal.globalRing T)).injective
    simpa only [Category.assoc] using congrArg (fun z => z ≫ e.hom) h
  · intro g
    obtain ⟨f,hf⟩ := (maps_bijective E (NaiveOrthogonal.globalRing T)).surjective (g ≫ e.hom)
    refine ⟨f ≫ e.inv,?_⟩
    change AffineGroupReduction.inclusion E ≫ f = g ≫ e.hom at hf
    change AffineGroupReduction.inclusion E ≫ (f ≫ e.inv) = g
    rw [← Category.assoc,hf,Category.assoc,e.hom_inv_id,Category.comp_id]

/-- Whole schematic maps, not only points, are reflected by same reduction. -/
theorem scheme_hom_ext (f g : E ⟶ T)
    (h : AffineGroupReduction.inclusion E ≫ f = AffineGroupReduction.inclusion E ≫ g) : f = g :=
  (scheme_maps_bijective E T).injective h

end LocalDensityMass.EtaleReduction
