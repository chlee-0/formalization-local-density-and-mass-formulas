import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusFiniteGeneration
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingInjection
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementarySkewModule

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
local instance finitePrimitiveHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance finitePrimitiveAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance finitePrimitiveGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance finitePrimitiveAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance finitePrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance schemeFinitePrimitiveCoordinateGroup : GrpObj
    (@AffineEtaleReduction.affine κ inferInstance
      (centralElementaryGamma G) inferInstance
      (NaiveOrthogonal.globalAlgebra (centralElementaryObject G))) :=
  AffineFieldFlat.coordinateGroup _

include hG in
/-- Same constructed E chooses finite primitive algebra generators;
they also span its existing skew module. No FG certificate supplied. -/
theorem centralPrimitiveSkew_generators :
    ∃ n : ℕ, ∃ r : Fin n → centralPrimitives G,
      Algebra.adjoin κ (Set.range fun j => (r j : centralElementaryGamma G)) = ⊤ ∧
      (letI := centralPrimitiveSkewModule G;
        Submodule.span (SkewPolynomial κ) (Set.range r) = ⊤) := by
  obtain ⟨cs,hgroup,hclosed,hsurj,hgen⟩ :=
    central_exists_character_closed_embedding_generation G hG
  let r : Fin cs.length → centralPrimitives G := fun i =>
    ⟨CharacterImageClosed.values cs i,(AffineHopf.primitive_iff _ _).mpr
      (CharacterImageClosed.values_comul cs i)⟩
  refine ⟨cs.length,r,hgen,?_⟩
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusFiniteGeneration.span_eq_top r hgen
    (centralEnvelopingEvaluation_injective G hG)

include hG in
/-- Derived skew κ[F] finite generation for same constructed P(E),
retaining the complete inputs and zero/empty cases. -/
theorem centralPrimitiveSkewFinite :
    letI := centralPrimitiveSkewModule G
    Module.Finite (SkewPolynomial κ) (centralPrimitives G) := by
  letI := centralPrimitiveSkewModule G
  obtain ⟨n,r,_,hr⟩ := centralPrimitiveSkew_generators G hG
  apply Module.Finite.of_fg_top
  exact Submodule.fg_def.mpr ⟨Set.range r,Set.finite_range r,hr⟩

end LocalDensityMass.AffineCenter
