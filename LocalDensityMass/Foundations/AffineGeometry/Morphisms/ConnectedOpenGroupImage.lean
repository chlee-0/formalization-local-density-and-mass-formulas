import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedOpenGroupImageCore
import LocalDensityMass.Geometry.Residual.ResidualIdentityFactor
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic

/-! Affine source/target image and field-geometry consumers.
The generic coset/clopen proof is exposed separately with the same public names. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ConnectedOpenGroupImage
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  (f : G ⟶ H) [IsMonHom f]

/-- The global affine comparison transports the whole connected
open-image argument to the scheme map. -/
theorem affine_surjective [Flat f.left] [ConnectedSpace H.left] : Surjective f.left := by
  let R := NaiveOrthogonal.globalRing H
  let S := NaiveOrthogonal.globalRing G
  letI := ComponentAffine.globalFiniteType H
  letI := ComponentAffine.globalFiniteType G
  letI := AffineFieldFlat.coordinateGroup H
  letI := AffineFieldFlat.coordinateGroup G
  letI := AffineFieldFlat.coordinate_isMonHom f
  letI : ConnectedSpace (PrimeSpectrum R) :=
    (ComponentAffine.globalIso H).hom.left.homeomorph.surjective.connectedSpace
      (ComponentAffine.globalIso H).hom.left.continuous
  letI := (AffineFieldFlat.coordinate_flat_iff f).mpr inferInstance
  have hs := surjective R S (AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f))
  rw [AffineFieldFlat.coordinate_expression] at hs
  change Surjective ((ComponentAffine.globalIso G).inv.left ≫ f.left ≫
    (ComponentAffine.globalIso H).hom.left) at hs
  exact (MorphismProperty.cancel_right_of_respectsIso @Surjective _ _).mp
    ((MorphismProperty.cancel_left_of_respectsIso @Surjective _ _).mp hs)

/-- Scheme-surjectivity supplies density for the whole flat-neighborhood/translation argument, without a flatness certificate. -/
theorem affine_flat [Surjective f.left] [IsReduced H.left] : Flat f.left :=
  DenseGroupFlatness.flat f f.left.surjective.denseRange

omit [IsAlgClosed k] in
/-- Affine finite-type field fibres, retaining their true pullback. -/
theorem field_geometry (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom]
    (K : Type u) [Field K] [Algebra k K] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
    IsAffine (T.obj E).left ∧ LocallyOfFiniteType (T.obj E).hom := by
  let e := AffineFieldFlat.fieldIso K E
  letI : Algebra K (NaiveOrthogonal.globalRing E ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : IsAffine ((Over.forget _).obj (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing E ⊗[k] K))) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (NaiveOrthogonal.globalRing E ⊗[k] K))))
  exact ⟨IsAffine.of_isIso ((Over.forget _).mapIso e).hom,
    by
      change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd _ _)
      infer_instance⟩

end LocalDensityMass.ConnectedOpenGroupImage
