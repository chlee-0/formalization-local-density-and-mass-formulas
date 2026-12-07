import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraDualNumbers
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Algebra.Algebra.Pi

/-! Milne12.18:product coordinates of the convolution dual give group-like elements. Product injectivity proves whole coalgebra spanning. -/
noncomputable section
open scoped TensorProduct
open WithConv
namespace LocalDensityMass.FiniteCoalgebraGroupLike
universe u
variable {k : Type u} [Field k] (C : Type u) [AddCommGroup C] [Module k C]
  [Coalgebra k C] [Module.Finite k C]

/-- The scalar character is represented by its finite bidual element. -/
def characterElement (f : WithConv (C →ₗ[k] k) →ₐ[k] k) : C :=
  (Module.evalEquiv k C).symm
    (f.toLinearMap.comp (WithConv.linearEquiv k (C →ₗ[k] k)).symm.toLinearMap)

/-- Every functional evaluates at the convolution character. -/
theorem character_evaluate (f : WithConv (C →ₗ[k] k) →ₐ[k] k) (φ : C →ₗ[k] k) :
    φ (characterElement C f) = f (toConv φ) :=
  Module.apply_evalEquiv_symm_apply k C φ _

/-- Multiplicativity reflected by all dual pairings gives the entire coproduct equation. -/
theorem character_comul (f : WithConv (C →ₗ[k] k) →ₐ[k] k) :
    Coalgebra.comul (R := k) (characterElement C f) =
      characterElement C f ⊗ₜ[k] characterElement C f := by
  apply FiniteCoalgebraDualNumbers.tensor_eq_of_pairings
  intro φ ψ
  calc
    FiniteCoalgebraDualNumbers.pairing C φ ψ (Coalgebra.comul (characterElement C f)) =
        (toConv φ * toConv ψ : WithConv (C →ₗ[k] k)) (characterElement C f) := rfl
    _ = f (toConv φ * toConv ψ) := by
      simpa only [toConv_ofConv] using character_evaluate C f
        (toConv φ * toConv ψ : WithConv (C →ₗ[k] k)).ofConv
    _ = f (toConv φ) * f (toConv ψ) := map_mul f _ _
    _ = FiniteCoalgebraDualNumbers.pairing C φ ψ
        (characterElement C f ⊗ₜ[k] characterElement C f) := by
      rw [FiniteCoalgebraDualNumbers.pairing_tmul,character_evaluate,character_evaluate]

/-- Unitality gives the counit value. -/
theorem character_counit (f : WithConv (C →ₗ[k] k) →ₐ[k] k) :
    Coalgebra.counit (R := k) (characterElement C f) = 1 := by
  have h := character_evaluate C f (Coalgebra.counit (R := k))
  change Coalgebra.counit (characterElement C f) = f 1 at h
  simpa only [map_one] using h

/-- EXISTING group-like predicate, with both equations derived. -/
theorem character_groupLike (f : WithConv (C →ₗ[k] k) →ₐ[k] k) :
    IsGroupLikeElem k (characterElement C f) :=
  ⟨character_counit C f,character_comul C f⟩

variable {ι : Type u} (e : WithConv (C →ₗ[k] k) ≃ₐ[k] (ι → k))

/-- Element representing the product projection. -/
def coordinate (i : ι) : C :=
  characterElement C ((Pi.evalAlgHom k (fun _ : ι => k) i).comp e.toAlgHom)

/-- The product coordinate is recovered for every functional. -/
theorem coordinate_evaluate (i : ι) (φ : C →ₗ[k] k) :
    φ (coordinate C e i) = e (toConv φ) i :=
  character_evaluate C _ φ

theorem coordinate_groupLike (i : ι) : IsGroupLikeElem k (coordinate C e i) :=
  character_groupLike C _

/-- Product injectivity kills a functional vanishing on all coordinates. -/
theorem functional_eq_zero (φ : C →ₗ[k] k)
    (h : ∀ i, φ (coordinate C e i) = 0) : φ = 0 := by
  have he : e (toConv φ) = e 0 := by
    ext i
    rw [map_zero]
    exact (coordinate_evaluate C e i φ).symm.trans (h i)
  have hz : toConv φ = (0 : WithConv (C →ₗ[k] k)) := e.injective he
  exact congrArg WithConv.ofConv hz

/-- Coordinate elements span the entire finite coalgebra. -/
theorem coordinate_span : Submodule.span k (Set.range (coordinate C e)) = ⊤ := by
  by_contra hn
  obtain ⟨φ,hφ,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  apply hφ
  apply functional_eq_zero C e φ
  intro i
  have hmem : φ (coordinate C e i) ∈
      (Submodule.span k (Set.range (coordinate C e))).map φ :=
    ⟨coordinate C e i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  rw [hzero] at hmem
  exact hmem

include e in
/-- Group-like elements span, without a supplied group-like family or basis. -/
theorem groupLike_span : Submodule.span k {x : C | IsGroupLikeElem k x} = ⊤ := by
  apply top_unique
  rw [← coordinate_span C e]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact coordinate_groupLike C e i)

variable {R : Type u} [AddCommGroup R] [Module k R] [Coalgebra k R]

include e in
/-- The same coalgebra map transports the entire spanning equation. -/
theorem image_mem_groupLike_span (j : C →ₗc[k] R) (x : C) :
    j x ∈ Submodule.span k {a : R | IsGroupLikeElem k a} := by
  have hle : Submodule.span k (Set.range (coordinate C e)) ≤
      (Submodule.span k {a : R | IsGroupLikeElem k a}).comap j.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ((coordinate_groupLike C e i).map j)
  apply hle
  rw [coordinate_span C e]
  trivial

end LocalDensityMass.FiniteCoalgebraGroupLike
