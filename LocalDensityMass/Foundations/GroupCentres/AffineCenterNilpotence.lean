import LocalDensityMass.Foundations.GroupCentres.AffineCenterUnipotence
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentUnitriangularEmbedding
import LocalDensityMass.Foundations.Unipotence.UnitriangularSchemeNilpotence

/-! A rationally unipotent affine group and its connected reduced
centre have a common finite central-series bound on every scheme test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance uniformSourceGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance uniformSourceCentreGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G

/-- ONE finite embedding supplies a common uniform lower-central bound
for the given group and same constructed centre over every scheme test. -/
theorem andCenter_uniform_lowerCentralSeries :
    ∃ N : ℕ,
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        (⊤ : Subgroup (X ⟶ G)).lowerCentralSeries N = ⊥) ∧
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        (⊤ : Subgroup (X ⟶ connectedCenterObject G)).lowerCentralSeries N = ⊥) := by
  obtain ⟨N,f,hf,hg⟩ := (SchemeLinear.closed_unitriangular_embedding_of_unipotent κ G hG)
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hf
  let j := connectedCenterInclusion G
  letI : IsMonHom j := connectedCenterInclusion_isMonHom G
  letI : IsClosedImmersion j.left := connectedCenterInclusion_closed G
  letI : IsMonHom (j ≫ f) := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion (j ≫ f).left := by
    change IsClosedImmersion (_ ≫ _)
    infer_instance
  exact ⟨N,Unitriangular.embedding_lowerCentralSeries_dim _ N f,
    Unitriangular.embedding_lowerCentralSeries_dim _ N (j ≫ f)⟩

/-- The same finite bound reaches both upper central series. -/
theorem andCenter_uniform_upperCentralSeries :
    ∃ N : ℕ,
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        Subgroup.upperCentralSeries (X ⟶ G) N = ⊤) ∧
      (∀ X : Over (NaiveOrthogonal.Base (A := κ)),
        Subgroup.upperCentralSeries (X ⟶ connectedCenterObject G) N = ⊤) := by
  obtain ⟨N,hU,hC⟩ := andCenter_uniform_lowerCentralSeries G hG
  exact ⟨N,fun X => Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp (hU X),
    fun X => Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp (hC X)⟩

theorem pointGroups_nilpotent
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group.IsNilpotent (X ⟶ G) := by
  obtain ⟨N,hU,_⟩ := andCenter_uniform_lowerCentralSeries G hG
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N,hU X⟩

theorem connectedCenterPointGroups_nilpotent
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group.IsNilpotent (X ⟶ connectedCenterObject G) := by
  obtain ⟨N,_,hC⟩ := andCenter_uniform_lowerCentralSeries G hG
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N,hC X⟩
end LocalDensityMass.AffineCenter
