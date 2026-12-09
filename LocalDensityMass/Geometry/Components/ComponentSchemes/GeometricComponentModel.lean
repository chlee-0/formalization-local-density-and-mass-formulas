import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModelCore
import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentUniversal

/-! Split geometric component schemes constructed from the component
congruence of an affine finite-type group. The coordinate ring may be nonreduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TopologicalSpace
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GeometricComponentModel
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]

variable (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Reindexing preserves the quotient group labels. -/
def classFunctions : (ConnectedComponents E.left → K) ≃ₐ[K] (Labels E → K) where
  toFun f c := f (ComponentPointGroup.classesEquiv E c)
  invFun f c := f ((ComponentPointGroup.classesEquiv E).symm c)
  left_inv f := by ext c; simp only [Equiv.apply_symm_apply]
  right_inv f := by ext c; simp only [Equiv.symm_apply_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Entire coordinate comparison agrees with the clopen construction. -/
theorem coordinates_classFunctions :
    (coordinates E).comp (classFunctions E).toAlgHom =
      SplitComponentUniversal.comparison (K := K) (ComponentAffine.globalIso E).hom.left.homeomorph := by
  letI := noetherian E
  letI : Finite (ConnectedComponents E.left) := scheme_connectedComponents_finite E.left
  letI : Fintype (ConnectedComponents E.left) := Fintype.ofFinite _
  letI : DecidableEq (ConnectedComponents E.left) := Classical.decEq _
  letI : DiscreteTopology (ConnectedComponents E.left) := connectedComponents_discrete E.left
  letI : Algebra.FiniteType K (NaiveOrthogonal.globalRing E) := ComponentAffine.globalFiniteType E
  apply ComponentGeometricPoint.split_maps_ext
  intro φ
  apply AlgHom.ext
  intro f
  change φ (coordinates E (classFunctions E f)) = _
  rw [coordinates, FiniteComponentIdempotents.splitAlgebraMap_evaluation]
  change f (ComponentPointGroup.classesEquiv E ((ComponentPointGroup.classesEquiv E).symm _)) = _
  rw [Equiv.apply_symm_apply]
  change _ = φ (FiniteComponentIdempotents.splitAlgebraMap _ _ f)
  rw [FiniteComponentIdempotents.splitAlgebraMap_evaluation]
  rfl

/-- Every finite-etale algebra target has a unique whole coordinate
factor through this constructed component scheme. -/
theorem coordinates_existsUnique_factor {B : Type u} [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.Etale K B]
    (φ : B →ₐ[K] NaiveOrthogonal.globalRing E) :
    ∃! ψ : B →ₐ[K] (Labels E → K), (coordinates E).comp ψ = φ := by
  letI := noetherian E
  letI : Finite (ConnectedComponents E.left) := scheme_connectedComponents_finite E.left
  obtain ⟨ψ,hψ,_⟩ := SplitComponentUniversal.finiteEtale_existsUnique_factor
    (ComponentAffine.globalIso E).hom.left.homeomorph φ
  refine ⟨(classFunctions E).toAlgHom.comp ψ,?_,?_⟩
  · change (coordinates E).comp ((classFunctions E).toAlgHom.comp ψ) = φ
    rw [← AlgHom.comp_assoc,coordinates_classFunctions]
    exact hψ
  · intro χ hχ
    apply AlgHom.ext
    intro b
    apply coordinates_injective E
    exact (AlgHom.congr_fun hχ b).trans
      (AlgHom.congr_fun (by
        rw [← AlgHom.comp_assoc,coordinates_classFunctions]
        exact hψ : (coordinates E).comp ((classFunctions E).toAlgHom.comp ψ) = φ) b).symm

/-- The scheme projection represents the finite-etale Hom functor. -/
theorem scheme_existsUnique_factor {B : Type u} [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.Etale K B]
    (f : E ⟶ AffineEtaleReduction.affine (A := K) B) :
    ∃! g : target E ⟶ AffineEtaleReduction.affine (A := K) B, projection E ≫ g = f := by
  let e := ComponentAffine.globalIso E
  obtain ⟨ψ,hψ,huniq⟩ := coordinates_existsUnique_factor E
    (AffineEtaleReduction.coordinates B (e.inv ≫ f))
  have hs : projection E ≫ AffineEtaleReduction.affineMap ψ = f := by
    change (e.hom ≫ AffineEtaleReduction.affineMap (coordinates E)) ≫ _ = _
    rw [Category.assoc, ← AffineEtaleReduction.affineMap_comp,hψ,
      AffineEtaleReduction.affineMap_coordinates, Iso.hom_inv_id_assoc]
  refine ⟨AffineEtaleReduction.affineMap ψ,hs,?_⟩
  intro g hg
  have hc := congrArg (fun z => AffineEtaleReduction.coordinates B (e.inv ≫ z)) hg
  have hc' : (coordinates E).comp (AffineEtaleReduction.coordinates B g) =
      AffineEtaleReduction.coordinates B (e.inv ≫ f) := by
    simpa only [e,projection,Category.assoc,Iso.inv_hom_id_assoc,
      AffineEtaleReduction.coordinates_comp,AffineEtaleReduction.coordinates_affineMap] using hc
  rw [← AffineEtaleReduction.affineMap_coordinates B g, huniq _ hc']

/-- Finite-etale group quotient universal property, with no factor or
compatibility witness supplied. -/
theorem group_existsUnique_factor {B : Type u} [CommRing B] [Algebra K B]
    [Module.Finite K B] [Algebra.Etale K B]
    [GrpObj (AffineEtaleReduction.affine (A := K) B)]
    (f : E ⟶ AffineEtaleReduction.affine (A := K) B) [IsMonHom f] :
    ∃! g : target E ⟶ AffineEtaleReduction.affine (A := K) B,
      projection E ≫ g = f ∧ IsMonHom g := by
  obtain ⟨g,hg,hu⟩ := scheme_existsUnique_factor E f
  have hcoord := AffineEtaleReduction.affineMap_coordinates B g
  have hm := factor_isMonHom E f (AffineEtaleReduction.coordinates B g) (by rw [hcoord]; exact hg)
  rw [hcoord] at hm
  exact ⟨g,⟨hg,hm⟩,fun z hz => hu z hz.1⟩

end LocalDensityMass.GeometricComponentModel
