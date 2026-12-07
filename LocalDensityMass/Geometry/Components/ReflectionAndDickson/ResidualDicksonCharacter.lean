import LocalDensityMass.Geometry.Components.ReflectionAndDickson.OrthogonalDicksonHom
import LocalDensityMass.Geometry.Residual.ResidualRegularPoint
import LocalDensityMass.Geometry.Components.ComponentSchemes.ResidualComponentTarget

/-! Rank-parity characters on even residual spaces.
The nonempty odd-order open kills their restrictions to same H0.
No rank-parity scheme morphism or component splitting is assumed. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.TranslatedOpenPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  (G : Over (NaiveOrthogonal.Base (A := K))) [GrpObj G]
  [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]

/-- An exponent-two character vanishes on a group with a nonempty
odd-order open. This uses translated rational pairs, not continuity of
an abstract point-group homomorphism. -/
theorem exponent_two_character_eq_one {B : Type*} [Group B]
    (φ : (AffineEtaleReduction.affine (A := K) K ⟶ G) →* B)
    (hB : ∀ b : B, b^2 = 1)
    (O : Set G.left) (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ x : AffineEtaleReduction.affine (A := K) K ⟶ G,
      x.left (IsLocalRing.closedPoint K) ∈ O → Odd (orderOf x))
    (z : AffineEtaleReduction.affine (A := K) K ⟶ G) : φ z = 1 := by
  have hk (x : AffineEtaleReduction.affine (A := K) K ⟶ G)
      (hx : x.left (IsLocalRing.closedPoint K) ∈ O) : φ x = 1 := by
    apply OddOrderTranslation.eq_one_of_coprime_powers (φ x)
      (Nat.coprime_two_right.mpr (hodd x hx))
    · rw [← map_pow,pow_orderOf_eq_one,map_one]
    · exact hB _
  obtain ⟨x,hx,hxz⟩ := pair_in_open G z O hO hne
  have h := hk (x*z) hxz
  rwa [map_mul,hk x hx,one_mul] at h
end LocalDensityMass.TranslatedOpenPoints

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance dicksonFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance dicksonProductGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance dicksonIdentityGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance dicksonIdentityInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance dicksonComponentGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance dicksonProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance dicksonIdentityAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance dicksonIdentityFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance dicksonProductAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance dicksonProductFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2

/-- Rank(g-1) parity on same even residual carrier, through
the proper quadratic point MulEquiv over a closed receiving field. -/
def residualEvenDicksonPointHom (i : ℕ) (heven : Even (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    (AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) →*
      Multiplicative (ZMod 2) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  exact (Quadratic.dicksonHom _ (L.residualEvenPolar_nondegenerate D (K := K) i heven)).comp
    (L.residualReducedOrthogonalMulEquiv D i K).toMonoidHom

/-- The H0 restriction of the even residual rank character. -/
def residualIdentityEvenDicksonPointHom (i : ℕ) (heven : Even (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) →*
      Multiplicative (ZMod 2) := by
  letI := L.residualProductProjection_isMonHom D i
  exact (L.residualEvenDicksonPointHom D i heven K).comp
    (GroupSchemeKernel.pointHom (L.residualIdentityInclusion D ≫ L.residualProductProjection D i) _)

/-- Same canonical H0's separability open supplies the odd-order
open. Every exponent-two character of its geometric point group is
therefore trivial, without a supplied open or continuity certificate. -/
theorem residualIdentityGeometric_exponent_two_character_eq_one {B : Type*} [Group B]
    (φ : (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityObject D) →* B)
    (hB : ∀ b : B, b^2 = 1)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityObject D) : φ p = 1 := by
  let K := AlgebraicClosure κ
  let H := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)
  letI : GrpObj H := Functor.grpObjObj
  letI : LocallyOfFiniteType H.hom := (GeometricComponentModel.field_geometry (K := K) _).2
  letI : IrreducibleSpace H.left := L.residualIdentity_geometric_irreducible D
  let e := L.residualIdentityGeometricPointEquiv D
  have ho (x : AffineEtaleReduction.affine (A := K) K ⟶ H)
      (hx : x.left (IsLocalRing.closedPoint K) ∈ L.residualIdentityGeometricSeparableLocus D) : Odd (orderOf x) := by
    apply L.residualIdentityGeometricPoint_odd_of_separable D x
    intro i
    letI := L.residualModule D i.val
    letI : Module.Finite K (K ⊗[κ] L.Residual D i.val) := Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange K)
    exact ((L.residualIdentityGeometricSeparableLocus_point D x).mp hx i).of_dvd
      (minpoly.dvd _ _ (LinearMap.aeval_self_charpoly _))
  have h := TranslatedOpenPoints.exponent_two_character_eq_one H
    (φ.comp e.toMonoidHom) hB (L.residualIdentityGeometricSeparableLocus D)
    (L.residualIdentityGeometricSeparableLocus_open D)
    (L.residualIdentityGeometric_separable_locus_nonempty D) ho (e.symm p)
  change φ (e (e.symm p)) = 1 at h
  rwa [e.apply_symm_apply] at h

/-- Every geometric H0 point has ZERO even-factor Dickson
character. A component-scheme character is not being assumed. -/
theorem residualIdentityEvenDicksonPointHom_eq_one (i : ℕ) (heven : Even (L.residualDimension D i))
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityObject D) :
    L.residualIdentityEvenDicksonPointHom D i heven (AlgebraicClosure κ) p = 1 := by
  apply L.residualIdentityGeometric_exponent_two_character_eq_one D
  intro b
  rw [pow_two]
  change b.toAdd + b.toAdd = 0
  exact CharTwo.add_self_eq_zero b.toAdd

/-- A genuine even-factor symmetry has its literal nonzero rank character. -/
theorem residualEvenDicksonPointHom_symmetry (i : ℕ) (heven : Even (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    letI := L.residualModule D i
    ∀ (v : K ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v ≠ 0),
      L.residualEvenDicksonPointHom D i heven K (L.residualSymmetryPoint D i K v hv) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  intro v hv
  change Multiplicative.ofAdd (Quadratic.dicksonValue _
    ((L.residualReducedOrthogonalMulEquiv D i K) (L.residualSymmetryPoint D i K v hv))) = _
  rw [L.residualSymmetryPoint_orthogonal D i K,Quadratic.dicksonValue_symmetry _
    (L.residualEvenPolar_nondegenerate D (K := K) i heven)]

/-- H0 inclusion followed by the component projection is the
unit as an entire residue field scheme map. -/
theorem residualIdentityInclusion_component :
    L.residualIdentityInclusion D ≫ L.residualComponentProjection D = 1 :=
  ComponentGalois.identityInclusion_identity (K := AlgebraicClosure κ) _

/-- Every supported even symmetry word has unit H-component value
over every receiving field, through its constructed H0 lift. -/
theorem residualSupportedEvenWord_component (i : ℕ) (K : Type u) [Field K] [Algebra κ K] :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    ∀ g : Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)),
      g ∈ Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) →
      (L.residualReducedOrthogonalMulEquiv D i K).symm g ≫ L.residualSupportedFactor D i ≫
        L.residualComponentProjection D = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  intro g hg
  obtain ⟨p,hp⟩ := L.exists_residualSupportedEvenIdentityLift D i K g hg
  rw [← Category.assoc,← hp,Category.assoc,L.residualIdentityInclusion_component D,MonObj.comp_one]

/-- A supported symmetry in a nondegenerate even factor
has NONUNIT value in the H component quotient. -/
theorem residualEvenSupportedSymmetry_component_ne_one (i : ℕ)
    (heven : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∀ (v : AlgebraicClosure κ ⊗[κ] L.Residual D i)
      (hv : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i) v ≠ 0),
      L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i ≫
        L.residualComponentProjection D ≠ 1 := by
  letI := L.residualModule D i
  intro v hv hp
  have hunit :
      (L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i) ≫
        ComponentGalois.componentProjection (K := AlgebraicClosure κ) (L.residualProductTarget D) = 1 := by
    dsimp only [residualComponentObject,residualComponentProjection,residualComponentGroup] at hp
    exact (Category.assoc _ _ _).trans hp
  obtain ⟨p₀,hp₀,_⟩ := ComponentGalois.identity_allScheme_factor (K := AlgebraicClosure κ)
    (L.residualProductTarget D) _
    (L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i) hunit
  let p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.residualIdentityObject D := p₀
  have hp' : p ≫ L.residualIdentityInclusion D =
      L.residualSymmetryPoint D i (AlgebraicClosure κ) v hv ≫ L.residualSupportedFactor D i := hp₀
  have h := L.residualIdentityEvenDicksonPointHom_eq_one D i heven p
  change L.residualEvenDicksonPointHom D i heven (AlgebraicClosure κ)
    (p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i) = 1 at h
  rw [← Category.assoc,hp',Category.assoc,L.residualSupportedFactor_projection D i i,
    L.residualSupportedFactorLeg_own D i,Category.comp_id,L.residualEvenDicksonPointHom_symmetry D i heven] at h
  change (1 : ZMod 2) = 0 at h
  exact one_ne_zero h

/-- Every odd supported factor has entire unit component map, including all
scheme tests. This uses its existing H0 section, not rank parity on a
degenerate odd polar form. -/
theorem residualOddSupportedFactor_component (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    L.residualSupportedFactor D i ≫ L.residualComponentProjection D = 1 := by
  rw [← L.residualOddIdentitySection_triangle D i ho,Category.assoc,
    L.residualIdentityInclusion_component D,MonObj.comp_one]

end LocalDensityMass.BasedLattice
