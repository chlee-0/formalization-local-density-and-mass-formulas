import LocalDensityMass.Foundations.Representations.CharacterIntersectionIdeals
import LocalDensityMass.Foundations.Representations.CharacterExtensionInvariant

/-! Finite chosen whole-subgroup recursion and Noetherian termination.
Maximality is on entire coordinate ideals of reached stages. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.CharacterSeriesTermination
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
open WholeCharacterIntersection CharacterExtensionInvariant

/-- Finite histories,starting at G and using only proper
whole cuts with the explicitly global extension property. -/
inductive Chosen : List (Character G) → Prop
  | nil : Chosen []
  | step {cs : List (Character G)} (prior : Chosen cs) (χ : Character G)
      (proper : (stage cs).inclusion ≫ χ.1 ≠ 1)
      (extension_proved : Extends (stage (χ :: cs))) : Chosen (χ :: cs)

theorem chosen_extends {cs : List (Character G)} (h : Chosen cs) : Extends (stage cs) := by
  cases h with
  | nil => exact top_extends
  | step prior χ proper he => exact he

/-- Noetherian maximality on reached whole defining ideals closes the finite
induction. Only the legitimate proper-step rule is an input. -/
theorem exists_terminal [IsNoetherianRing (NaiveOrthogonal.globalRing G)]
    (step : ∀ (cs : List (Character G)), Extends (stage cs) →
      (letI := (stage cs).group; (𝟙 (stage cs).object) ≠ 1) →
        ∃ χ : Character G, (stage cs).inclusion ≫ χ.1 ≠ 1 ∧ Extends (stage (χ :: cs))) :
    ∃ cs : List (Character G), Chosen cs ∧ Extends (stage cs) ∧
      (letI := (stage cs).group; (𝟙 (stage cs).object) = 1) := by
  classical
  let S : Set (Submodule (NaiveOrthogonal.globalRing G) (NaiveOrthogonal.globalRing G)) :=
    {I | ∃ cs : List (Character G), Chosen cs ∧ CharacterIntersectionIdeals.ideal cs = I}
  have hs : S.Nonempty := ⟨CharacterIntersectionIdeals.ideal [],[],Chosen.nil,rfl⟩
  obtain ⟨I,⟨cs,hc,hI⟩,hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance :
      IsNoetherian (NaiveOrthogonal.globalRing G) (NaiveOrthogonal.globalRing G))) S hs
  refine ⟨cs,hc,chosen_extends hc,?_⟩
  letI := (stage cs).group
  by_contra hn
  obtain ⟨χ,hχ,he⟩ := step cs (chosen_extends hc) hn
  apply hmax (CharacterIntersectionIdeals.ideal (χ :: cs)) ⟨χ :: cs,Chosen.step hc χ hχ he,rfl⟩
  rw [← hI]
  exact CharacterIntersectionIdeals.ideal_lt_cut cs χ hχ

/-- Triviality of the terminal whole stage detects the unit on every
scheme,including nonaffine and infinitesimal tests. -/
theorem terminal_unit_iff (cs : List (Character G))
    (ht : letI := (stage cs).group; (𝟙 (stage cs).object) = 1)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∀ χ ∈ cs, p ≫ χ.1 = 1) ↔ p = 1 := by
  letI := (stage cs).group
  letI : IsMonHom (stage cs).inclusion := (stage cs).isMonHom
  constructor
  · intro hp
    obtain ⟨u,hu⟩ := (factors_iff cs X p).mpr hp
    have hz : u = 1 := by
      have h := congrArg (fun v => u ≫ v) ht
      simpa only [Category.comp_id,MonObj.comp_one] using h
    rw [← hu,hz,MonObj.one_comp]
  · intro hp χ hm
    letI : IsMonHom χ.1 := χ.2
    rw [hp,MonObj.one_comp]

/-- The same finite characters jointly separate all scheme-valued
points of G. No geometric-point lifting principle is used. -/
theorem terminal_separates (cs : List (Character G))
    (ht : letI := (stage cs).group; (𝟙 (stage cs).object) = 1)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G) :
    (∀ χ ∈ cs, p ≫ χ.1 = q ≫ χ.1) ↔ p = q := by
  constructor
  · intro hp
    have hd : p * q⁻¹ = 1 := (terminal_unit_iff cs ht X _).mp (by
      intro χ hm
      letI : IsMonHom χ.1 := χ.2
      rw [MonObj.mul_comp,GrpObj.inv_comp,hp χ hm,mul_inv_cancel])
    exact mul_inv_eq_one.mp hd
  · intro hp χ hm
    rw [hp]
end LocalDensityMass.CharacterSeriesTermination
