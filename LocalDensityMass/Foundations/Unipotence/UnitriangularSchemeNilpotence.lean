import LocalDensityMass.Foundations.Unipotence.UnitriangularNilpotence
import LocalDensityMass.Foundations.Unipotence.UnitriangularEmbeddingCriterionBasic

/-! Uniform central-series bounds through the represented matrix group
and closed group inclusion,on every scheme test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Unitriangular
attribute [local instance] Over.cartesianMonoidalCategory
variable (A : Type u) [CommRing A] (n : ℕ)
local instance nilpotentSchemeTarget : GrpObj (object A n) := groupObject A n

theorem scheme_lowerCentralSeries_dim (X : Over (NaiveOrthogonal.Base (A := A))) :
    (⊤ : Subgroup (X ⟶ object A n)).lowerCentralSeries n = ⊥ :=
  faithful_lowerCentralSeries_dim (schemePointsMulEquiv A n X).toMonoidHom
    (schemePointsMulEquiv A n X).injective

theorem scheme_upperCentralSeries_dim (X : Over (NaiveOrthogonal.Base (A := A))) :
    Subgroup.upperCentralSeries (X ⟶ object A n) n = ⊤ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp
    (scheme_lowerCentralSeries_dim A n X)

variable {k : Type u} [Field k] (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  (N : ℕ)
local instance nilpotentEmbeddingTarget : GrpObj (object k N) := groupObject k N

/-- Inclusion and whole represented matrices give the same bound for
every test, without receiving reducedness/flatness or a nilpotence certificate. -/
theorem embedding_lowerCentralSeries_dim (f : E ⟶ object k N) [IsMonHom f]
    [IsClosedImmersion f.left] (X : Over (NaiveOrthogonal.Base (A := k))) :
    (⊤ : Subgroup (X ⟶ E)).lowerCentralSeries N = ⊥ := by
  let e := schemePointsMulEquiv k N X
  let g := e.toMonoidHom.comp (embeddingTestPoints E N f X)
  exact faithful_lowerCentralSeries_dim g
    (e.injective.comp (embeddingTestPoints_injective E N f X))
end LocalDensityMass.Unitriangular
