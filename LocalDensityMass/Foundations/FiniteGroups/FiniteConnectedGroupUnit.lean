import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeGlobalFinite
import LocalDensityMass.Foundations.Representations.GeometricUnitriangularFixedVectors
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGeometricSplit
import LocalDensityMass.Geometry.Components.ComponentSchemes.SplitComponentUniversal
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Residual.SymplecticNormalFixedSpace

/-! Finite reduced connected algebras over a closed field are scalar. finite smooth connected affine group schemes are the unit scheme. A closed
subgroup killed by a finite group map is finite through its whole unit fibre. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteConnectedGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Module.Finite K R] [IsReduced R] [ConnectedSpace (PrimeSpectrum R)]

/-- Residue splitting and connected-component factorization force
every element to be scalar, including its full coefficient. -/
theorem algebraMap_surjective : Function.Surjective (algebraMap K R) := by
  classical
  letI : Subsingleton (ConnectedComponents (PrimeSpectrum R)) := ⟨fun x y => by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe y
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [PreconnectedSpace.connectedComponent_eq_univ,PreconnectedSpace.connectedComponent_eq_univ]⟩
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  letI := Fintype.ofFinite (MaximalSpectrum R)
  let e := Homeomorph.refl (PrimeSpectrum R)
  let a := FiniteEtaleGeometric.reducedSplit (K := K) (R := R)
  let f := SplitComponentUniversal.factor e a.symm.toAlgHom
  let c : ConnectedComponents (PrimeSpectrum R) :=
    ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty (PrimeSpectrum R)))
  intro r
  refine ⟨f (a r) c,?_⟩
  have hf : f (a r) = algebraMap K (ConnectedComponents (PrimeSpectrum R) → K) (f (a r) c) := by
    funext d
    exact congrArg (f (a r)) (Subsingleton.elim d c)
  have he := AlgHom.congr_fun (SplitComponentUniversal.comparison_factor e a.symm.toAlgHom) (a r)
  change SplitComponentUniversal.comparison e (f (a r)) = a.symm (a r) at he
  rw [hf,AlgHom.commutes,a.symm_apply_apply] at he
  exact he

variable (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]
  [IsAffine E.left] [Smooth E.hom] [IsFinite E.hom] [ConnectedSpace E.left]

omit [GrpObj E] in
/-- The global coordinate scheme retains connectedness under its Gamma-Spec isomorphism, and finite Smooth geometry supplies reducedness. -/
theorem coordinate_algebraMap_surjective :
    Function.Surjective (algebraMap K (NaiveOrthogonal.globalRing E)) := by
  letI : Module.Finite K (NaiveOrthogonal.globalRing E) := ComponentAffine.finiteScheme_globalFinite E
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  letI : ConnectedSpace (PrimeSpectrum (NaiveOrthogonal.globalRing E)) :=
    (ComponentAffine.globalIso E).hom.left.homeomorph.surjective.connectedSpace
      (ComponentAffine.globalIso E).hom.left.continuous
  exact algebraMap_surjective

/-- Every rational point of the finite smooth connected group is the
unit, derived from whole coordinate scalar recovery. -/
theorem point_eq_one (p : AffineEtaleReduction.affine (A := K) K ⟶ E) : p = 1 := by
  apply (cancel_mono (ComponentAffine.globalIso E).hom).mp
  apply (AffineEtaleReduction.coordinatesEquiv (NaiveOrthogonal.globalRing E)).injective
  apply AlgHom.ext
  intro r
  obtain ⟨a,rfl⟩ := coordinate_algebraMap_surjective E r
  rw [AlgHom.commutes,AlgHom.commutes]

/-- Rational closed-field reduced-map detection yields the entire identity
map=unit equation, not merely point-set triviality. -/
theorem identity_eq_one : (𝟙 E : E ⟶ E) = 1 := by
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  apply AffineGeometricFinite.reduced_maps_ext_closed
  intro p
  rw [Category.comp_id,MonObj.comp_one,point_eq_one E p]

/-- The unit has its scheme inverse: the finite smooth
connected group is isomorphic to the unit scheme. -/
def unitIso : E ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) where
  hom := CartesianMonoidalCategory.toUnit E
  inv := η[E]
  hom_inv_id := (identity_eq_one E).symm
  inv_hom_id := Subsingleton.elim _ _

/-- Every group morphism from this group is the whole trivial map,
including all nonreduced or nonaffine scheme tests by postcomposition. -/
theorem group_map_eq_one {G : Over (NaiveOrthogonal.Base (A := K))} [GrpObj G]
    (f : E ⟶ G) [IsMonHom f] : f = 1 := by
  rw [← Category.id_comp f,identity_eq_one E,MonObj.one_comp]
end LocalDensityMass.FiniteConnectedGroup

namespace LocalDensityMass.GroupSchemeKernel
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (q : G ⟶ H) [IsMonHom q] [IsFinite q.left]

omit [GrpObj G] [IsMonHom q] in
/-- Finite q gives a finite whole scheme unit fibre, without reduction,
Smoothness, connectedness, centrality or point-count hypotheses. -/
theorem projection_finite : IsFinite (object q).hom := by
  letI : IsFinite (baseProjection q).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (scheme_isPullback q) inferInstance
  have he : (baseProjection q).left ≫ (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).hom =
      (object q).hom := (baseProjection q).w
  rw [← he]
  change IsFinite ((baseProjection q).left ≫ 𝟙 _)
  infer_instance

/-- A genuinely closed subgroup killed by q lifts through the whole finite
kernel, and is therefore finite. No finite-image certificate is received. -/
theorem closed_source_finite {E : Over (NaiveOrthogonal.Base (A := k))}
    (f : E ⟶ G) [IsClosedImmersion f.left] (hf : f ≫ q = 1) : IsFinite E.hom := by
  let i := lift q f hf
  letI : IsClosedImmersion i.left := lift_closed q f hf
  letI := projection_finite q
  have he : i.left ≫ (object q).hom = E.hom := i.w
  rw [← he]
  infer_instance
end LocalDensityMass.GroupSchemeKernel
