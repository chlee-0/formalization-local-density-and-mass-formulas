import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentUnitriangularEmbedding
import LocalDensityMass.Invariants.UnitriangularPowerExponent

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable [CharP κ 2] (hG : SchemeLinear.IsUnipotent G)
include hG

local instance powerUniformGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance powerUniformCentreGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G

/-- Finite closed embedding supplies ONE common exponent over every scheme test.
No exponent certificate, field-valued receiving restriction, or algebraicity is supplied. -/
theorem andCenter_uniform_twoPower :
    ∃ N : ℕ,
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p : X ⟶ G), p^(2^N) = 1) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := κ)))
        (p : X ⟶ connectedCenterObject G), p^(2^N) = 1) := by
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
  exact ⟨N,Unitriangular.embedding_twoPower _ N f,
    Unitriangular.embedding_twoPower _ N (j ≫ f)⟩

/-- The exponent bound is a whole base-field square-iteration equation. -/
theorem center_uniform_whole_twoPower :
    ∃ N : ℕ, (𝟙 (connectedCenterObject G))^(2^N) = 1 := by
  obtain ⟨N,_,hC⟩ := andCenter_uniform_twoPower G hG
  exact ⟨N,hC _ _⟩
end LocalDensityMass.AffineCenter
