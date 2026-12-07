import LocalDensityMass.Foundations.Representations.FiniteCharacterProduct
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterTermination

/-! Whole finite character intersections inside same constructed E their
closed group geometry and feed the first-image extension producer. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable (hG : SchemeLinear.IsUnipotent G)
include hG

local instance characterProductGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance characterProductAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance characterProductFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance characterProductComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance characterProductGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- The same constructed E supplies a finite Ga-product group mono and
its entire polynomial coordinate map. Closedness/surjectivity and
coordinate generation are not assumed or concluded by this theorem. -/
theorem central_exists_finite_character_product_mono :
    ∃ cs : List (WholeCharacterIntersection.Character (centralElementaryObject G)),
      (letI := ProductGroup.groupObject (FiniteAdditiveProductCoordinates.factors κ cs.length);
        IsMonHom (FiniteCharacterProduct.map cs)) ∧
      Mono (FiniteCharacterProduct.map cs) ∧
      NaiveOrthogonal.affineOverHomEquiv (FiniteAdditiveProductCoordinates.Ring κ cs.length)
        (centralElementaryObject G)
        (FiniteCharacterProduct.map cs ≫ (FiniteAdditiveProductCoordinates.iso κ cs.length).hom) =
        FiniteCharacterProduct.coordinates cs := by
  obtain ⟨cs,hc,he,ht,hs⟩ := centralCharacterIntersection_exists_terminal_separating G hG
  exact ⟨cs,FiniteCharacterProduct.map_isMonHom cs,FiniteCharacterProduct.mono cs ht,
    FiniteCharacterProduct.coordinate_triangle cs⟩
end LocalDensityMass.AffineCenter
