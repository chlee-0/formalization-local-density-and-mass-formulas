import LocalDensityMass.Foundations.Smoothness.ResidualProductMapSmoothness
import LocalDensityMass.Foundations.Smoothness.TangentSmoothness

/-! Smoothness and surjectivity of the residual product map, and identification of
its scheme-theoretic kernel. The smoothness argument applies the
tangent-space criterion over the algebraic closure of the residue field. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] f07Prop5aSourceGroup f07Prop5aTargetGroup f07Prop5aPhiHom

/-- The residual product map is smooth and surjective, and its
scheme-theoretic kernel equals the reduced kernel on all test schemes. -/
theorem residual_product_map_smooth_surjective :
    Smooth (L.residualProductMap D m hm).left ∧
    Surjective (L.residualProductMap D m hm).left ∧
    ∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
      (g : X ⟶ L.componentResidueObject D m),
      g ≫ L.residualProductMap D m hm = 1 ↔
        ∃! u : X ⟶ L.residualReducedKernelObject D m hm,
          u ≫ L.residualReducedKernelSourceInclusion D m hm = g :=
  L.residual_product_mapof_smoothness D m hm (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))

end LocalDensityMass.BasedLattice
