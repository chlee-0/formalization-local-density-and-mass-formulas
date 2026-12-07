import LocalDensityMass.Foundations.Representations.WholeCharacterIntersection
import Mathlib.RingTheory.Noetherian.Basic

/-! Whole defining ideals increase strictly under nontrivial character
cuts. The witness is the regular Ga coordinate, not a radical. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.CharacterIntersectionIdeals
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
open WholeCharacterIntersection

def ideal (cs : List (Character G)) : Ideal (NaiveOrthogonal.globalRing G) :=
  RingHom.ker (NaiveOrthogonal.globalPullback (stage cs).inclusion).toRingHom

def value {X : Over (NaiveOrthogonal.Base (A := k))} (χ : X ⟶ AdditiveGroupScheme.object k) :
    NaiveOrthogonal.globalRing X := (AdditiveGroupScheme.schemePointsMulEquiv k X χ).toAdd

theorem value_comp {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (p : X ⟶ Y) (χ : Y ⟶ AdditiveGroupScheme.object k) :
    value (p ≫ χ) = NaiveOrthogonal.globalPullback p (value χ) := by
  exact congrArg Multiplicative.toAdd (AdditiveGroupScheme.schemePoints_comp k p χ)

theorem value_zero_iff {X : Over (NaiveOrthogonal.Base (A := k))}
    (χ : X ⟶ AdditiveGroupScheme.object k) : value χ = 0 ↔ χ = 1 := by
  constructor
  · intro h
    apply (AdditiveGroupScheme.schemePointsMulEquiv k X).injective
    change value χ = value (1 : X ⟶ AdditiveGroupScheme.object k)
    rw [h]
    exact (AdditiveGroupScheme.schemePoints_one k X).symm
  · intro h
    rw [h]
    exact AdditiveGroupScheme.schemePoints_one k X

/-- Entire coordinate composition for the same whole cut. -/
theorem cut_coordinate (cs : List (Character G)) (χ : Character G) (r : NaiveOrthogonal.globalRing G) :
    NaiveOrthogonal.globalPullback (stage (χ :: cs)).inclusion r =
      NaiveOrthogonal.globalPullback (projection (stage cs) χ)
        (NaiveOrthogonal.globalPullback (stage cs).inclusion r) := by
  change NaiveOrthogonal.globalPullback (projection (stage cs) χ ≫ (stage cs).inclusion) r = _
  simp [NaiveOrthogonal.globalPullback] <;> rfl

theorem ideal_le_cut (cs : List (Character G)) (χ : Character G) : ideal cs ≤ ideal (χ :: cs) := by
  intro r hr
  change NaiveOrthogonal.globalPullback (stage cs).inclusion r = 0 at hr
  change NaiveOrthogonal.globalPullback (stage (χ :: cs)).inclusion r = 0
  rw [cut_coordinate,hr,map_zero]
  rfl

/-- The character coordinate witnesses strictness of whole
ideals. No affine/reduced/Noetherian/dimension premise is needed here. -/
theorem ideal_lt_cut (cs : List (Character G)) (χ : Character G)
    (hχ : (stage cs).inclusion ≫ χ.1 ≠ 1) : ideal cs < ideal (χ :: cs) := by
  let N := stage cs
  letI := N.group
  letI : IsMonHom N.inclusion := N.isMonHom
  letI : IsMonHom χ.1 := χ.2
  have hk : (stage (χ :: cs)).inclusion ≫ χ.1 = 1 := by
    change (GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1) ≫ N.inclusion) ≫ χ.1 = 1
    rw [Category.assoc,GroupSchemeKernel.inclusion_identity]
  have hm : value χ.1 ∈ ideal (χ :: cs) := by
    change NaiveOrthogonal.globalPullback (stage (χ :: cs)).inclusion (value χ.1) = 0
    rw [← value_comp,hk]
    exact AdditiveGroupScheme.schemePoints_one k _
  have hn : value χ.1 ∉ ideal cs := by
    intro hz
    apply hχ
    apply (value_zero_iff _).mp
    rw [value_comp]
    exact hz
  exact lt_iff_le_not_ge.mpr ⟨ideal_le_cut cs χ,fun h => hn (h hm)⟩
end LocalDensityMass.CharacterIntersectionIdeals
