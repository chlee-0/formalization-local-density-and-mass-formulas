import LocalDensityMass.Invariants.StageCongruenceLimitMaps

/-! Reconstructing the whole Cho point from its terminal-stage family. -/

noncomputable section

namespace LocalDensityMass

open IsLocalRing Manuscript.Section07

universe u

variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

namespace DyadicBase

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- Both directions of an algebra isomorphism act continuously by
precomposition on the congruence towers. -/
def congruencePointLimitCongr (e : B ≃ₐ[A] C) :
    letI (a : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
    letI (a : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
    D.CongruencePointLimit C ≃ₜ D.CongruencePointLimit B := by
  letI (a : ℕ) : TopologicalSpace (B →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
  letI (a : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
  refine
    { toFun := D.congruencePointLimitPrecomp e.toAlgHom
      invFun := D.congruencePointLimitPrecomp e.symm.toAlgHom
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := D.continuous_congruencePointLimitPrecomp e.toAlgHom
      continuous_invFun := D.continuous_congruencePointLimitPrecomp e.symm.toAlgHom }
  · intro w
    apply Subtype.ext
    funext a
    apply AlgHom.ext
    intro x
    change w.val a (e (e.symm x)) = w.val a x
    rw [e.apply_symm_apply]
  · intro w
    apply Subtype.ext
    funext a
    apply AlgHom.ext
    intro x
    change w.val a (e.symm (e x)) = w.val a x
    rw [e.symm_apply_apply]

end DyadicBase

namespace BasedLattice

variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F]
  [IsAdicComplete (maximalIdeal A) A] {n : ℕ} (L : BasedLattice A F n)

local notation "B" => fun m => AffineEtaleReduction.GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "bound" => L.geometricDilatationStage_identityDefect D 0

/-- A whole Cho compatible family is the same as a compatible family at
any terminal stage, with the algebra equivalence at each depth. -/
def densityStagePointLimitHomeomorph (m : ℕ) (hm : bound ≤ m) :
    letI (a : ℕ) : TopologicalSpace (B m →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
    letI (a : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
    D.CongruencePointLimit C ≃ₜ D.CongruencePointLimit (B m) :=
  D.congruencePointLimitCongr (L.wholeRhoSourceAlgEquiv D m hm).symm

/-- Both restrictions of the terminal family use the same Cho input,
with the literal successor and the full chain to stage zero. -/
theorem density_StagePointLimitHomeomorph_restrict
    (m : ℕ) (hm : bound ≤ m) (hs : bound ≤ m + 1) (w : D.CongruencePointLimit C) :
    D.congruencePointLimitPrecomp (L.geometricDilatationStage_successorMap D m)
        (L.densityStagePointLimitHomeomorph D (m + 1) hs w) =
      L.densityStagePointLimitHomeomorph D m hm w ∧
    D.congruencePointLimitPrecomp (L.chainCoordinateMap D m)
        (L.densityStagePointLimitHomeomorph D m hm w) =
      D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D 0) w :=
  L.wholeRhoToSourceCongruenceLimit_comparisons D m w

/-- The inverse homeomorphism reconstructs an integral whole Cho point
from any compatible family at a terminal stage. -/
def densityIntegralStageLimitHomeomorph [TopologicalSpace A] [IsTopologicalRing A]
    (m : ℕ) (hm : bound ≤ m) (hA : IsAdic (maximalIdeal A)) :
    letI : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
    letI (a : ℕ) : TopologicalSpace (B m →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
    (C →ₐ[A] A) ≃ₜ D.CongruencePointLimit (B m) := by
  letI : TopologicalSpace (C →ₐ[A] A) := affineIntegralPointTopology
  letI (a : ℕ) : TopologicalSpace (B m →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
  letI (a : ℕ) : TopologicalSpace (C →ₐ[A] CongruenceRing D.uniformizer (a + 1)) := ⊥
  letI : Algebra.FiniteType A C :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType A (B m))
      (L.wholeRhoSourceAlgEquiv D m hm).symm
  exact (D.integralPointCongruenceHomeomorph hA).trans
    (L.densityStagePointLimitHomeomorph D m hm)

/-- At every depth the returned coordinate is the reduction of
the integral point transported along the terminal-stage map. -/
theorem density_IntegralStageLimitHomeomorph_apply
    [TopologicalSpace A] [IsTopologicalRing A] (m : ℕ) (hm : bound ≤ m)
    (hA : IsAdic (maximalIdeal A)) (x : C →ₐ[A] A) (a : ℕ) :
    (L.densityIntegralStageLimitHomeomorph D m hm hA x).val a =
      (Ideal.Quotient.mkₐ A (Ideal.span ({D.uniformizer ^ (a + 1)} : Set A))).comp
        (x.comp (L.wholeRhoToSourceCoordinateMap D m)) := by
  change (D.congruencePointLimitPrecomp (L.wholeRhoToSourceCoordinateMap D m)
    (D.integralPointCongruenceLimit x)).val a = _
  rw [D.integralPointCongruenceLimit_precomp, D.integralPointCongruenceLimit_apply]

end BasedLattice

end LocalDensityMass
