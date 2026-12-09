import LocalDensityMass.Foundations.Representations.LinearTwoGroupFixedVectors
import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Unitriangular groups defined over a receiving field have faithful
finite matrices and common fixed vectors, without descent of the group. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GeometricUnitriangular
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K]
  (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]

/-- The forward array is faithful because the whole second array is its inverse. -/
def matrixHom (n : ℕ) : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) K) K →*
    Matrix (Fin n) (Fin n) K where
  toFun x := x.matrix
  map_one' := rfl
  map_mul' _ _ := rfl

omit E in
theorem matrixHom_injective (n : ℕ) : Function.Injective (matrixHom (K := K) n) := by
  intro x y h
  have hm : x.matrix = y.matrix := h
  have hi : x.inverse = y.inverse := by
    calc
      x.inverse = x.inverse * (y.matrix*y.inverse) := by rw [y.mul_inverse,Matrix.mul_one]
      _ = x.inverse * (x.matrix*y.inverse) := by rw [hm]
      _ = y.inverse := by rw [← Matrix.mul_assoc,x.inverse_mul,Matrix.one_mul]
  exact NaiveOrthogonal.Point.ext (H := (0 : Matrix (Fin n) (Fin n) K)) hm hi

/-- A closed group embedding constructs faithful finite matrices on
K-points of E. E is allowed to be defined only over K. -/
theorem faithful_matrices (hE : Unitriangular.HasClosedGroupEmbedding E) :
    ∃ n : ℕ, ∃ jM : (AffineEtaleReduction.affine (A := K) K ⟶ E) →*
      Matrix (Fin n) (Fin n) K, Function.Injective jM := by
  obtain ⟨n,f,hf,hg⟩ := hE
  letI := Unitriangular.groupObject K n
  letI := NaiveOrthogonal.groupObject (0 : Matrix (Fin n) (Fin n) K)
  letI := hg
  letI := hf
  letI := Unitriangular.inclusion_isMonHom K n
  letI := Unitriangular.inclusion_closed K n
  letI : Mono f := Over.mono_of_mono_left _
  letI : Mono (Unitriangular.inclusion K n) := Over.mono_of_mono_left _
  let X := AffineEtaleReduction.affine (A := K) K
  let e := NaiveOrthogonal.affinePointsMulEquiv (0 : Matrix (Fin n) (Fin n) K) K
  let j := GroupSchemeKernel.pointHom (f ≫ Unitriangular.inclusion K n) X
  refine ⟨n,(matrixHom n).comp (e.toMonoidHom.comp j),?_⟩
  intro p q he
  have he' := e.injective (matrixHom_injective n he)
  exact (cancel_mono (f ≫ Unitriangular.inclusion K n)).mp he'

variable {k : Type u} [Field k] [Fintype k] [CharP k 2]
  [Algebra k K] [Algebra.IsAlgebraic k K]

include k in
/-- Every nonzero finite-dimensional representation of a geometric
unitriangular group has a common fixed vector. No k-model for E is input. -/
theorem common_fixed (hE : Unitriangular.HasClosedGroupEmbedding E)
    {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    (ρ : (AffineEtaleReduction.affine (A := K) K ⟶ E) →* Module.End K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ p, ρ p v = v := by
  obtain ⟨n,jM,hi⟩ := faithful_matrices E hE
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  exact LinearTwoGroupFixedVectors.common_fixed (k := k) jM hi ρ
    (SchemeLinear.points_isTwoGroup_of_unitriangular E hE _)
end LocalDensityMass.GeometricUnitriangular

namespace LocalDensityMass.AffineGeometricFinite
variable {K : Type u} [Field K] [IsAlgClosed K]
  {X Y : Over (NaiveOrthogonal.Base (A := K))}
  [IsAffine X.left] [IsAffine Y.left] [LocallyOfFiniteType X.hom] [IsReduced X.left]

/-- On a reduced affine finite-type source over a closed field, its rational points detect the entire map, including every nonreduced scheme test. -/
theorem reduced_maps_ext_closed (f g : X ⟶ Y)
    (h : ∀ p : AffineEtaleReduction.affine (A := K) K ⟶ X, p ≫ f = p ≫ g) : f = g := by
  let R := NaiveOrthogonal.globalRing X
  let S := NaiveOrthogonal.globalRing Y
  letI : Algebra.FiniteType K R := ComponentAffine.globalFiniteType X
  have he : NaiveOrthogonal.globalPullback f = NaiveOrthogonal.globalPullback g := by
    apply AlgHom.ext
    intro a
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := K)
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
