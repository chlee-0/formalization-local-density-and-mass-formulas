import LocalDensityMass.Geometry.Residual.ResidualProduct

noncomputable section
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance oddIdentityFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) :=
  L.residualReducedQuadraticGroup D i
local instance oddIdentityProductGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
/-- Own-factor identity and all-other-factor units, as scheme maps. -/
def residualSupportedFactorLeg (i j : ℕ) :
    Over.mk (L.residualReducedQuadraticProjection D i) ⟶ Over.mk (L.residualReducedQuadraticProjection D j) :=
  if h : i = j then eqToHom (congrArg (fun t => Over.mk (L.residualReducedQuadraticProjection D t)) h) else 1

theorem residualSupportedFactorLeg_own (i : ℕ) : L.residualSupportedFactorLeg D i i = 𝟙 _ := by
  simp [residualSupportedFactorLeg]

theorem residualSupportedFactorLeg_isMonHom (i j : ℕ) : IsMonHom (L.residualSupportedFactorLeg D i j) := by
  classical
  unfold residualSupportedFactorLeg
  split_ifs with h
  · subst j
    simp only [eqToHom_refl]
    infer_instance
  · apply ProductGroup.isMonHom_of_points
    · intro X
      exact MonObj.comp_one _
    · intro X p q
      simp only [MonObj.comp_one,mul_one]

/-- The finite-support product gives a supported scheme map;
omitted zero factors remain units by the retained all-scheme terminal law. -/
def residualSupportedFactor (i : ℕ) :
    Over.mk (L.residualReducedQuadraticProjection D i) ⟶ L.residualProductTarget D :=
  Pi.lift (f := L.residualProductFamily D) (fun j => L.residualSupportedFactorLeg D i j.val)

theorem residualSupportedFactor_projection (i j : ℕ) :
    L.residualSupportedFactor D i ≫ L.residualProductProjection D j = L.residualSupportedFactorLeg D i j := by
  by_cases hj : j ∈ L.residualIndices D
  · rw [L.residualProductProjection_active D j hj]
    exact Pi.lift_comp_π _ _
  · letI := L.residualReducedQuadraticTest_subsingleton D j hj (Over.mk (L.residualReducedQuadraticProjection D i))
    exact Subsingleton.elim _ _

theorem residualSupportedFactor_isMonHom (i : ℕ) : IsMonHom (L.residualSupportedFactor D i) := by
  letI : ∀ j : ↑(L.residualIndices D), GrpObj (L.residualProductFamily D j) :=
    fun j => L.residualReducedQuadraticGroup D j.val
  letI : ∀ j : ↑(L.residualIndices D), IsMonHom (L.residualSupportedFactorLeg D i j.val) :=
    fun j => L.residualSupportedFactorLeg_isMonHom D i j.val
  exact @ProductGroup.lift_isMonHom _ _ _ _ (L.residualProductFamily D)
    (fun j => L.residualReducedQuadraticGroup D j.val) _
    (Over.mk (L.residualReducedQuadraticProjection D i)) (L.residualReducedQuadraticGroup D i)
    (fun j => L.residualSupportedFactorLeg D i j.val)
    (fun j => L.residualSupportedFactorLeg_isMonHom D i j.val)


end LocalDensityMass.BasedLattice
