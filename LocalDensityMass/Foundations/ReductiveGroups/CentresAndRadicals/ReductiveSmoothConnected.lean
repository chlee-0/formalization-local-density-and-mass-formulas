import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreBaseChangeBasis
import LocalDensityMass.Geometry.Residual.GeometricReductivity
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupIso
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange

/-! # reductivity gives two of the three TauCeti reductive conjuncts

For an affine group `G` over a field `k` with `SchemeLinear.IsReductive G`, and any group
structure on `affine (globalRing G)` (in use: `AffineFieldFlat.coordinateGroup G`):
* `nativeFT_smooth_of_isReductive`: the finite-type Hopf algebra is smooth over `k`
 (existing `AffineReducedField.global_smooth`);
* `connectedSpace_algebraicClosure_tensor_of_isReductive`: `Spec (AlgebraicClosure k ⊗[k] Γ(G))` is
 connected (from the geometric fibre, through `ComponentAffine.globalIso` and the existing
 `LeftTensorGroup.iso`);
* `nativeFT_geometricallyConnected_of_isReductive`: TauCeti geometric connectedness of the Hopf algebra;
* `GeometricRadicalClause k H`: the third conjunct of TauCeti `reductiveCommHopfAlgProperty k H`
 (normal Hopf ideals of the `AlgebraicClosure k` base change with geometrically connected, smooth
 unipotent quotient are the augmentation ideal);
* `nativeFT_reductive_iff_geometricRadicalClause`: for the Hopf algebra of a natively
 reductive group, TauCeti reductivity is EQUIVALENT to this third conjunct alone.
No reducedness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

/-- The third conjunct of TauCeti `reductiveCommHopfAlgProperty k H`: every normal Hopf ideal of
the base change to `AlgebraicClosure k` whose quotient is geometrically connected and smooth
unipotent is the augmentation ideal. -/
def GeometricRadicalClause (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) : Prop :=
  ∀ I : HopfIdeal (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H),
    I.IsNormal →
      geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.quotient
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I).obj →
      smoothUnipotentCommHopfAlgProperty (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.quotient
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I) →
      I = HopfIdeal.augmentation (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
    (LocalDensityMass.NaiveOrthogonal.globalRing G))]

/-- The finite-type Hopf algebra of a natively reductive group is smooth. -/
theorem nativeFT_smooth_of_isReductive (hG : LocalDensityMass.SchemeLinear.IsReductive G) :
    Algebra.Smooth k (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)) := by
  haveI : Smooth G.hom := hG.smooth
  exact LocalDensityMass.AffineReducedField.global_smooth G

/-- The base change of the global ring to `AlgebraicClosure k` has
connected prime spectrum, from the geometric fibre. -/
theorem connectedSpace_algebraicClosure_tensor_of_isReductive
    (hG : LocalDensityMass.SchemeLinear.IsReductive G) :
    ConnectedSpace (PrimeSpectrum
      (AlgebraicClosure k ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) := by
  haveI := hG.geometric_connected
  let e := (Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k)
      (AlgebraicClosure k))).mapIso (LocalDensityMass.ComponentAffine.globalIso G) ≪≫
    LocalDensityMass.LeftTensorGroup.iso (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)
      (AlgebraicClosure k)
  have h : ConnectedSpace (LocalDensityMass.AffineEtaleReduction.affine (A := AlgebraicClosure k)
      (AlgebraicClosure k ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)).left :=
    e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous
  exact h

/-- TauCeti geometric connectedness of the Hopf algebra
of a natively reductive group. -/
theorem nativeFT_geometricallyConnected_of_isReductive
    (hG : LocalDensityMass.SchemeLinear.IsReductive G) :
    geometricallyConnectedCommHopfAlgProperty k
      (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)).obj :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k
    (AlgebraicClosure k) _).2 (connectedSpace_algebraicClosure_tensor_of_isReductive G hG)

/-- For the Hopf algebra of a natively reductive group, TauCeti reductivity is
equivalent to its third conjunct `GeometricRadicalClause` alone. -/
theorem nativeFT_reductive_iff_geometricRadicalClause
    (hG : LocalDensityMass.SchemeLinear.IsReductive G) :
    reductiveCommHopfAlgProperty k (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G))
      ↔ GeometricRadicalClause k
          (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)) := by
  rw [reductiveCommHopfAlgProperty_iff]
  exact ⟨fun h => h.2.2, fun hU => ⟨nativeFT_smooth_of_isReductive G hG,
    nativeFT_geometricallyConnected_of_isReductive G hG, hU⟩⟩

end

end LocalDensityMass.Foundations.ReductiveGroups
