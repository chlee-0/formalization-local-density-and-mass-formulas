import LocalDensityMass.Foundations.FlagVarieties.AffineCoactionFlags
import LocalDensityMass.Foundations.HopfAlgebras.ScalarLoweringCoaction
import LocalDensityMass.Foundations.FlatDescent.TensorFiniteCoefficientFamily
import LocalDensityMass.Geometry.Smoothening.AffineHopf

/-! Rational scheme unipotence kills every scalar group-like
character using finite representations and their whole flags. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineUnipotentGroupLike
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]
local instance affineUnipotent : IsAffine (AffineEtaleReduction.affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Every scalar group-like is1, with finite support/coaction/basis/eigenvector proof. -/
theorem groupLike_eq_one (hR : SchemeLinear.IsUnipotent (AffineEtaleReduction.affine (A := k) R)) :
    letI native : HopfAlgebra k R := AffineHopf.hopf (k := k) R
    letI : Module k R := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra k R := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (K : Type u) [Field K] [Algebra k K] (a : K ⊗[k] R), IsGroupLikeElem K a → a = 1 := by
  letI native : HopfAlgebra k R := AffineHopf.hopf (k := k) R
  letI : Module k R := native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
  letI : Coalgebra k R := native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
  intro K _ _ a ha
  obtain ⟨s,hs⟩ := TensorFiniteCoefficientFamily.tensor_bound a
  let V : Submodule k R := AffineFiniteCoalgebraCore.carrier (k := k) R s
  let I : V →ₗ[k] R := V.subtype
  let δ : V →ₗ[k] V ⊗[k] R := AffineFiniteCoalgebraCore.coaction (k := k) R s
  obtain ⟨v,hv⟩ := hs V (fun r hr => FiniteCoordinateSubcomodule.generator_mem
    (AffineFiniteCoordinate.delta (k := k) R) s (AffineFiniteCoordinate.epsilon (k := k) R)
    (AffineFiniteCoordinate.epsilon_delta (k := k) R) r hr)
  have hδ : ∀ w, TensorProduct.map I LinearMap.id (δ w) = Coalgebra.comul (R := k) (I w) := by
    intro w
    exact FiniteCoordinateSubcomodule.coaction_spec (AffineFiniteCoordinate.delta (k := k) R)
      s (AffineFiniteCoordinate.delta_coassoc (k := k) R) w
  obtain ⟨N,b,hb⟩ := FiniteCoordinateRepresentation.adapted_basis R s hR
  apply ScalarSubcomodule.groupLike_eq_one K I δ hδ V.injective_subtype b hb a ha v
  exact (ScalarSubcomodule.inclusion_apply K I v).trans hv

end LocalDensityMass.AffineUnipotentGroupLike

namespace LocalDensityMass.AffineScalarTriviality
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (AffineEtaleReduction.affine (A := k) R)]

/-- Scalar surjectivity gives only the group unit on every scheme test. -/
theorem all_points_one (hs : Function.Surjective (algebraMap k R)) :
    ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
      (p : X ⟶ AffineEtaleReduction.affine (A := k) R), p = 1 := by
  intro X p
  apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
  apply AlgHom.ext
  intro x
  obtain ⟨a,ha⟩ := hs x
  rw [← ha]
  exact ((NaiveOrthogonal.affineOverHomEquiv R X p).commutes a).trans
    ((NaiveOrthogonal.affineOverHomEquiv R X 1).commutes a).symm

end LocalDensityMass.AffineScalarTriviality
