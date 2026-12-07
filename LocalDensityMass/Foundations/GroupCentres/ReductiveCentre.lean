import LocalDensityMass.Geometry.Residual.GeometricReductivity
import LocalDensityMass.Foundations.GroupCentres.AffineCenterGroup

/-! The multiplicative-type criterion for the scheme-theoretic center of a reductive
group, expressed in geometric coordinates and including nilpotents. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClassicalCriteria.ReductiveCentre
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- A geometric group-like basis of the whole coordinate Hopf algebra.
The basis need not be finite. No reducedness or smoothness of C is assumed. -/
def GeometricGroupLikeBasis
    (C : Over (NaiveOrthogonal.Base (A := k))) [GrpObj C] [IsAffine C.left] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
    let CK := B.obj C
    letI : GrpObj CK := Functor.grpObjObj
    letI : IsAffineHom C.hom := isAffineHom_of_isAffine C.hom
    letI : IsAffine CK.left := inferInstanceAs (IsAffine (pullback C.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K)))
    let R := NaiveOrthogonal.globalRing CK
    letI : GrpObj (AffineEtaleReduction.affine (A := K) R) := AffineFieldFlat.coordinateGroup CK
    ∃ I : Type u, ∃ b : Basis I K R,
      (∀ i, AffineEtaleReduction.comultiplication (A := K) R (b i) = b i ⊗ₜ[K] b i) ∧
      (∀ i, AffineEtaleReduction.counit (A := K) R (b i) = 1)

/-- Milne corrected2022, Corollary17.62(a), as an EXPLICIT classical premise.
For every smooth connected reductive affine group over ANY field,
the same whole scheme-theoretic centre is geometrically diagonalizable. The
coordinate criterion is equivalent to multiplicative type; see the exact whole
Hopf-algebra argument. No particular
quotient, central map, basis or reducedness certificate is supplied here. -/
def Criterion (k : Type u) [Field k] : Prop :=
  ∀ (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G],
    ∀ hG : SchemeLinear.IsReductive G,
      letI : IsAffine G.left := hG.affine
      let C := AffineCenter.centerObject G
      letI : GrpObj C := AffineCenter.centerGroup G
      letI : IsAffine C.left := inferInstanceAs (IsAffine (Spec _))
      GeometricGroupLikeBasis C

end LocalDensityMass.ClassicalCriteria.ReductiveCentre
