import LocalDensityMass.Geometry.Components.ReflectionAndDickson.OrthogonalDicksonKernel
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ResidualDicksonCharacter

/-! Exact residual Dickson kernel on canonical-closure points.
The full finite support product is retained, including omitted zero factors. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance dicksonKernelFactor (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance dicksonKernelProduct : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance dicksonKernelIdentity : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance dicksonKernelComponent : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance dicksonKernelProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance dicksonKernelHAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance dicksonKernelHFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2

/-- Supported factor value, with its whole scheme type retained. -/
def residualProductSupportedPoint (i : ℕ) (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualProductTarget D) : X ⟶ L.residualProductTarget D :=
  p ≫ L.residualProductProjection D i ≫ L.residualSupportedFactor D i

/-- Every test point is its ORDERED finite product of supported factor
values. No commutativity or abstract label product is received. -/
theorem residualProductPoint_ordered_support
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.residualProductTarget D) :
    ((Finset.univ.toList : List ↑(L.residualIndices D)).map
      (fun i => L.residualProductSupportedPoint D i.val X p)).prod = p := by
  classical
  apply (L.residualProductIsLimit D).hom_ext
  intro ⟨j⟩
  letI := L.residualProductProjection_isMonHom D j
  let ρ := GroupSchemeKernel.pointHom (L.residualProductProjection D j) X
  change ρ _ = ρ p
  rw [map_list_prod,List.map_map]
  dsimp only [Function.comp_def]
  by_cases hj : j ∈ L.residualIndices D
  · let k : ↑(L.residualIndices D) := ⟨j,hj⟩
    have h := OrderedSupport.prod_single (Finset.univ.toList : List ↑(L.residualIndices D))
      (Finset.nodup_toList _) (fun i => ρ (L.residualProductSupportedPoint D i.val X p))
      k (by simp) (by
        intro i _ hik
        change (p ≫ L.residualProductProjection D i.val ≫ L.residualSupportedFactor D i.val) ≫ L.residualProductProjection D j = 1
        rw [Category.assoc,Category.assoc,L.residualSupportedFactor_projection]
        have hne : i.val ≠ j := by intro he; exact hik (Subtype.ext he)
        have hleg : L.residualSupportedFactorLeg D i.val j = 1 := by simp [residualSupportedFactorLeg,hne]
        rw [hleg,MonObj.comp_one,MonObj.comp_one])
    rw [h]
    change (p ≫ L.residualProductProjection D j ≫ L.residualSupportedFactor D j) ≫ L.residualProductProjection D j = _
    rw [Category.assoc,Category.assoc,L.residualSupportedFactor_projection D j j,
      L.residualSupportedFactorLeg_own D j,Category.comp_id]
    rfl
  · letI := L.residualReducedQuadraticTest_subsingleton D j hj X
    exact Subsingleton.elim _ _

/-- Finite family of even-factor rank characters. -/
def residualDicksonCoordinates (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    (AffineEtaleReduction.affine (A := κ) K ⟶ L.residualProductTarget D) →*
      ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) where
  toFun p i := L.residualEvenDicksonPointHom D i.val ((L.mem_evenResidualIndices D i.val).mp i.property).2 K
    (p ≫ L.residualProductProjection D i.val)
  map_one' := by
    funext i
    letI := L.residualProductProjection_isMonHom D i.val
    rw [MonObj.one_comp,map_one]
    rfl
  map_mul' p q := by
    funext i
    letI := L.residualProductProjection_isMonHom D i.val
    change L.residualEvenDicksonPointHom D i.val _ K ((p*q) ≫ L.residualProductProjection D i.val) = _
    rw [MonObj.mul_comp,map_mul]
    rfl

/-- Zero rank character on an even factor constructs an even
word in the same quadratic group and hence unit supported component. -/
theorem residualEvenPoint_component_of_dickson_eq_one (i : ℕ)
    (he : Even (L.residualDimension D i))
    (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ Over.mk (L.residualReducedQuadraticProjection D i))
    (hp : L.residualEvenDicksonPointHom D i he K p = 1) :
    p ≫ L.residualSupportedFactor D i ≫ L.residualComponentProjection D = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let e := L.residualReducedOrthogonalMulEquiv D i K
  have hg : e p ∈ Quadratic.quadraticEvenSymmetrySubgroup
      (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) := by
    apply (Quadratic.dicksonValue_eq_zero_iff_even _ (L.residualEvenPolar_nondegenerate D (K := K) i he) _).mp
    exact hp
  have h := L.residualSupportedEvenWord_component D i K (e p) hg
  rwa [e.symm_apply_apply] at h

/-- Exact kernel equation on same canonical-closure field tests.
The reverse implication uses whole quadratic even words and supported
products; H0 membership is not inferred from point labels. -/
theorem residualDicksonCoordinates_kernel_iff
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) :
    p ≫ L.residualComponentProjection D = 1 ↔ L.residualDicksonCoordinates D (AlgebraicClosure κ) p = 1 := by
  constructor
  · intro hp
    obtain ⟨a₀,ha₀,_⟩ := ComponentGalois.identity_allScheme_factor (K := AlgebraicClosure κ)
      (L.residualProductTarget D) _ p hp
    let a : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
        L.residualIdentityObject D := a₀
    have ha : a ≫ L.residualIdentityInclusion D = p := ha₀
    funext i
    have h := L.residualIdentityEvenDicksonPointHom_eq_one D i.val
      ((L.mem_evenResidualIndices D i.val).mp i.property).2 a
    change L.residualEvenDicksonPointHom D i.val ((L.mem_evenResidualIndices D i.val).mp i.property).2 (AlgebraicClosure κ)
      (a ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i.val) = _ at h
    rw [← Category.assoc,ha] at h
    exact h
  · intro hp
    let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
    let φ := GroupSchemeKernel.pointHom (L.residualComponentProjection D) X
    have heach (i : ↑(L.residualIndices D)) :
        φ (p ≫ L.residualProductProjection D i.val ≫ L.residualSupportedFactor D i.val) = 1 := by
      rcases Nat.even_or_odd (L.residualDimension D i.val) with he | ho
      · have hi : i.val ∈ L.evenResidualIndices D := Finset.mem_filter.mpr ⟨i.property,he⟩
        exact L.residualEvenPoint_component_of_dickson_eq_one D i.val he (AlgebraicClosure κ)
          (p ≫ L.residualProductProjection D i.val) (congrFun hp ⟨i.val,hi⟩)
      · change (p ≫ L.residualProductProjection D i.val ≫ L.residualSupportedFactor D i.val) ≫ L.residualComponentProjection D = 1
        rw [Category.assoc,Category.assoc,L.residualOddSupportedFactor_component D i.val ho,MonObj.comp_one,MonObj.comp_one]
    change φ p = 1
    rw [← L.residualProductPoint_ordered_support D X p,map_list_prod,List.map_map]
    apply List.prod_eq_one
    rintro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact heach i

/-- H0 lift, unique on the triangle, from only
vanishing of the finite family of even-factor rank characters. -/
theorem residualDicksonCoordinates_unique_identity_lift
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D)
    (hp : L.residualDicksonCoordinates D (AlgebraicClosure κ) p = 1) :
    ∃! a : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualIdentityObject D,
      a ≫ L.residualIdentityInclusion D = p :=
  ComponentGalois.identity_allScheme_factor (K := AlgebraicClosure κ) (L.residualProductTarget D) _ p
    ((L.residualDicksonCoordinates_kernel_iff D p).mpr hp)

end LocalDensityMass.BasedLattice
