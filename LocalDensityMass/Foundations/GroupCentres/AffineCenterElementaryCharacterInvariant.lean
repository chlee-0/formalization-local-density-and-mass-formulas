import LocalDensityMass.Foundations.Representations.CharacterExtensionInvariant
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstImageExtension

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

local instance characterInvariantGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance characterInvariantAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance characterInvariantFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance characterInvariantComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance characterInvariantGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- CHOSEN-stage induction step: the preceding global extension
property constructs a proper whole cut with that same property.
This is an explicit induction hypothesis, not a generation/termination claim.
All first-image/kernel/FF/Witt inputs are produced from the stage. -/
theorem centralCharacterIntersection_exists_extending_cut
    (cs : List (WholeCharacterIntersection.Character (centralElementaryObject G)))
    (hExt : CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage cs))
    (hN : letI := (WholeCharacterIntersection.stage cs).group
      (𝟙 (WholeCharacterIntersection.stage cs).object) ≠ 1) :
    ∃ χ : WholeCharacterIntersection.Character (centralElementaryObject G),
      (WholeCharacterIntersection.stage cs).inclusion ≫ χ.1 ≠ 1 ∧
        ¬ IsIso (WholeCharacterIntersection.projection (WholeCharacterIntersection.stage cs) χ) ∧
        CharacterExtensionInvariant.Extends (WholeCharacterIntersection.stage (χ :: cs)) := by
  let N := WholeCharacterIntersection.stage cs
  letI := N.group
  letI : IsMonHom N.inclusion := N.isMonHom
  letI : IsClosedImmersion N.inclusion.left := N.closed
  letI : IsAffine N.object.left := (WholeCharacterIntersection.geometry cs).1
  letI : GrpObj (affine (A := κ) (NaiveOrthogonal.globalRing N.object)) := AffineFieldFlat.coordinateGroup N.object
  obtain ⟨r,hr,hδ,hq,hK⟩ := centralClosedSubgroup_exists_first_image_character_extension G hG N.inclusion hN
  let R := NaiveOrthogonal.globalRing N.object
  letI := PrimitiveImageAlgebra.group (k := κ) R r hδ
  let q := (ComponentAffine.globalIso N.object).hom ≫ PrimitiveImageAlgebra.projection (k := κ) R r
  letI : IsMonHom q := hq
  let jH := PrimitiveImageAlgebra.inclusion (k := κ) R r
  letI : IsMonHom jH := PrimitiveImageAlgebra.inclusion_isMonHom R r hδ
  letI : IsClosedImmersion jH.left := PrimitiveImageAlgebra.inclusion_closed R r hδ
  letI : Mono jH := Over.mono_of_mono_left _
  let ψ := q ≫ jH
  letI : IsMonHom ψ := CategoryTheory.instIsMonHomComp _ _
  have hψ : ψ ≠ 1 := by
    intro hz
    change ((ComponentAffine.globalIso N.object).hom ≫
      PrimitiveImageAlgebra.projection (k := κ) R r) ≫ PrimitiveImageAlgebra.inclusion (k := κ) R r = 1 at hz
    rw [Category.assoc,PrimitiveImageAlgebra.factor_triangle R r hδ] at hz
    have hn : AffinePrimitiveAdditiveMap.map (k := κ) R r = 1 := by
      apply (cancel_epi (ComponentAffine.globalIso N.object).hom).mp
      rw [hz,MonObj.comp_one]
    apply hr
    exact AffinePrimitiveAdditiveMap.map_injective R
      (hn.trans (CharacterExtensionInvariant.primitive_map_zero R).symm)
  obtain ⟨ξ,hξ,hξr⟩ := hExt ψ
  let χ : WholeCharacterIntersection.Character (centralElementaryObject G) := ⟨ξ,hξ⟩
  have hn : N.inclusion ≫ χ.1 ≠ 1 := by rw [hξr]; exact hψ
  refine ⟨χ,hn,WholeCharacterIntersection.step_not_isIso N χ hn,?_⟩
  exact CharacterExtensionInvariant.cut_extends N χ q jH hξr.symm hExt hK
end LocalDensityMass.AffineCenter
