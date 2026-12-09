import LocalDensityMass.Foundations.FiniteGroups.AffineGeometricFiniteness
import LocalDensityMass.Foundations.Representations.GeometricTwoGroupFixedVectors
import LocalDensityMass.Geometry.Residual.SymplecticTransvections
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth

/-! Fixed spaces of normal subgroups and the natural symplectic action.
The zero space is included. No reductivity or radical assertion is an input. -/
noncomputable section
open Module CategoryTheory
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.NormalFixedSpace
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : G →* Module.End k V) (N : Subgroup G)

/-- The whole fixed space, with every actor in the literal subgroup. -/
def fixed : Submodule k V where
  carrier := {v | ∀ g ∈ N, ρ g v = v}
  zero_mem' g _ := (ρ g).map_zero
  add_mem' hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  smul_mem' a x hx g hg := by rw [map_smul,hx g hg]

/-- Normality makes the entire fixed space invariant under the ambient action. -/
theorem stable [N.Normal] (g : G) {v : V} (hv : v ∈ fixed ρ N) :
    ρ g v ∈ fixed ρ N := by
  intro n hn
  have hc : g⁻¹*n*g ∈ N := by
    simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem n hn g⁻¹
  have h := congrArg (fun z => ρ g z) (hv (g⁻¹*n*g) hc)
  have he : g*(g⁻¹*n*g) = n*g := by simp only [← mul_assoc,mul_inv_cancel,one_mul]
  simpa only [← Module.End.mul_apply,← map_mul,he] using h

end LocalDensityMass.NormalFixedSpace

namespace LocalDensityMass.Quadratic
attribute [local instance] Over.cartesianMonoidalCategory
variable {K W : Type u} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  (B : LinearMap.BilinForm K W) (hB : B.IsAlt)

/-- The whole bilinear-isometry group acts on its vector space. -/
def polarNaturalRepresentation : polarIsometryGroup B →* Module.End K W where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

include hB in
/-- Transvections force every invariant subspace to be zero or the entire space.
There is no positive-rank, finite-field or supplied irreducibility premise. -/
theorem symplectic_invariant_subspace (hN : B.Nondegenerate) (S : Submodule K W)
    (hS : ∀ g : polarIsometryGroup B, ∀ v ∈ S, g.val v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases hz : S = ⊥
  · exact Or.inl hz
  right
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  apply top_unique
  intro w _
  by_cases hw : w = 0
  · simpa only [hw] using S.zero_mem
  obtain ⟨g,_,hg⟩ := transvectionSubgroup_transitive B hB hN v w hv0 hw
  exact hg ▸ hS g v hv

include hB in
/-- A normal subgroup with one nonzero common fixed vector is trivial.
The proof uses normality and the same transvection action, not reductivity. -/
theorem symplectic_normal_eq_bot_of_fixed (hN : B.Nondegenerate)
    (N : Subgroup (polarIsometryGroup B)) [N.Normal]
    (hfix : ∃ v : W, v ≠ 0 ∧ ∀ g ∈ N, g.val v = v) : N = ⊥ := by
  let ρ := polarNaturalRepresentation B
  let S := NormalFixedSpace.fixed ρ N
  have hS : S = ⊤ := by
    rcases symplectic_invariant_subspace B hB hN S
      (fun g _ hv => NormalFixedSpace.stable ρ N g hv) with hz | ht
    · obtain ⟨v,hv,hfix⟩ := hfix
      have hm : v ∈ S := hfix
      rw [hz] at hm
      exact False.elim (hv hm)
    · exact ht
  apply bot_unique
  intro g hg
  change g = 1
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  have hw : w ∈ S := by rw [hS]; trivial
  exact hw g hg

include hB in
/-- A normal image of an affine finite-type geometric two-group in the symplectic group is trivial, including the zero-dimensional target. -/
theorem symplectic_normal_image_eq_one
    {k : Type u} [Field k] [Fintype k] [CharP k 2]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Module.Finite K W]
    (E : CategoryTheory.Over (NaiveOrthogonal.Base (A := k)))
    [CategoryTheory.GrpObj E] [AlgebraicGeometry.IsAffine E.left]
    [AlgebraicGeometry.LocallyOfFiniteType E.hom]
    (ρ : (AffineEtaleReduction.affine (A := k) K ⟶ E) →* polarIsometryGroup B)
    (hE : IsPGroup 2 (AffineEtaleReduction.affine (A := k) K ⟶ E))
    (hN : B.Nondegenerate) [ρ.range.Normal] : ∀ p, ρ p = 1 := by
  classical
  by_cases hz : Subsingleton W
  · letI := hz
    intro p
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    exact Subsingleton.elim _ _
  letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hz
  obtain ⟨v,hv,hfix⟩ := AffineTwoGroupFixedVectors.common_fixed E
    ((polarNaturalRepresentation B).comp ρ) hE
  have hr : ρ.range = ⊥ := symplectic_normal_eq_bot_of_fixed B hB hN ρ.range
    ⟨v,hv,by
      intro g hg
      obtain ⟨p,rfl⟩ := hg
      exact hfix p⟩
  intro p
  have hp : ρ p ∈ ρ.range := ⟨p,rfl⟩
  rwa [hr,Subgroup.mem_bot] at hp

end LocalDensityMass.Quadratic

namespace LocalDensityMass.AffineGeometricFinite
open AlgebraicGeometry
variable {k : Type u} [Field k]
  {X Y : Over (NaiveOrthogonal.Base (A := k))}
  [IsAffine X.left] [IsAffine Y.left] [LocallyOfFiniteType X.hom] [IsReduced X.left]

/-- Reduced affine finite-type maps are detected by all closure
points. Nilpotence is proved first; reducedness is used only at the end. -/
theorem reduced_maps_ext (f g : X ⟶ Y)
    (h : ∀ p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ X,
      p ≫ f = p ≫ g) : f = g := by
  let R := NaiveOrthogonal.globalRing X
  let S := NaiveOrthogonal.globalRing Y
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType X
  have he : NaiveOrthogonal.globalPullback f = NaiveOrthogonal.globalPullback g := by
    apply AlgHom.ext
    intro a
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply nilpotent_of_closure_points_zero (k := k)
    intro θ
    have hp := congrArg (fun q => q ≫ (ComponentAffine.globalIso Y).hom)
      (h (AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso X).inv))
    simp only [Category.assoc] at hp
    rw [← AffineFieldFlat.coordinate_expression f,← AffineFieldFlat.coordinate_expression g,
      ← AffineEtaleReduction.affineMap_comp,← AffineEtaleReduction.affineMap_comp] at hp
    have hc := congrArg (fun p => AffineEtaleReduction.coordinates S p) hp
    simp only [AffineEtaleReduction.coordinates_affineMap] at hc
    exact (map_sub θ _ _).trans (sub_eq_zero.mpr (AlgHom.congr_fun hc a))
  apply (cancel_mono (ComponentAffine.globalIso Y).hom).mp
  rw [← AffineFieldFlat.coordinate_square f,← AffineFieldFlat.coordinate_square g,he]

end LocalDensityMass.AffineGeometricFinite

namespace LocalDensityMass.AffineReducedField
open AlgebraicGeometry
variable {k : Type u} [Field k]

/-- An affine smooth scheme over a field is reduced: use its Gamma-Spec square and the proved whole smooth-coordinate reducedness theorem. -/
theorem smooth_reduced (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [Smooth E.hom] : IsReduced E.left := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra.Smooth k R := global_smooth E
  letI : _root_.IsReduced R := SmoothFieldReduced.reduced (K := k)
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := k) R)) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso E)).hom

end LocalDensityMass.AffineReducedField
