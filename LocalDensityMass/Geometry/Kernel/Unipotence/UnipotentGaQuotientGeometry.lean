import LocalDensityMass.Foundations.FiniteGroups.FiniteFieldInvariantQuotient
import LocalDensityMass.Foundations.GroupCentres.AffineCenterScalar
import LocalDensityMass.Foundations.LatticeTheory.NormalGaInvariant
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup

/-! Scalar connectedness for the same normal invariant quotient.
Only given source geometry is supplied; quotient geometry is derived. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.ClosedGa
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
local instance inheritanceGaGroup : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance inheritanceGaAffine : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G] [IsAffine G.left] [Smooth G.hom]
  (j : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]

/-- Universal centrality implies range normality on every scheme test. -/
theorem normal_of_universallyCentral
    (hc : ∀ (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ AdditiveGroupScheme.object κ)
      (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X) (q : Y ⟶ G),
      Commute (f ≫ (p ≫ j)) q)
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom j X).range.Normal := by
  refine ⟨?_⟩
  intro a ha g
  obtain ⟨p,rfl⟩ := ha
  refine ⟨p,?_⟩
  have hp : Commute (p ≫ j) g := by
    simpa only [Category.id_comp] using hc X p X (𝟙 X) g
  change p ≫ j = g * (p ≫ j) * g⁻¹
  rw [← hp.eq,mul_inv_cancel_right]

variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)),
  (GroupSchemeKernel.pointHom j X).range.Normal)
local instance inheritanceFinite : LocallyOfFiniteType G.hom := inferInstance
local instance inheritanceQGroup : GrpObj (quotientObject j hN) := quotientGroup j hN
local instance inheritanceQAffine : IsAffine (quotientObject j hN).left := inferInstanceAs (IsAffine (Spec _))
local instance inheritanceQSmooth : Smooth (quotientObject j hN).hom :=
  FiniteFieldInvariantQuotient.smooth j hN

/-- Both Gamma/scalar comparisons transport connected source pullbacks
through the derived surjective quotient, retaining the same scalar coordinate Q. -/
theorem quotient_geometric_connected
    [hconn : ConnectedSpace (AffineCenter.geometricCoordinateObject G (AlgebraicClosure κ)).left] :
    ConnectedSpace (AffineCenter.geometricCoordinateObject (quotientObject j hN) (AlgebraicClosure κ)).left := by
  let K := AlgebraicClosure κ
  let eG := AffineCenter.geometricCoordinateIso G K
  letI : ConnectedSpace
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj G).left :=
    eG.inv.left.homeomorph.surjective.connectedSpace eG.inv.left.continuous
  letI : ConnectedSpace
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (quotientObject j hN)).left :=
    FiniteFieldInvariantQuotient.connected_pullback j hN _
  let eQ := AffineCenter.geometricCoordinateIso (quotientObject j hN) K
  exact eQ.hom.left.homeomorph.surjective.connectedSpace eQ.hom.left.continuous
end LocalDensityMass.ClosedGa
