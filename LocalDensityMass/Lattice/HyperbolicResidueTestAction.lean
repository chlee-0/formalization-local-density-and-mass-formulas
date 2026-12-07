import LocalDensityMass.Lattice.HyperbolicResidueAction
import LocalDensityMass.Lattice.HyperbolicResidueBlockAction

/-! The whole canonical quotient actions on the same residue scheme test
in Lemma `lem:beta-hyperbolic-extension`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

attribute [local instance] originalResidualModule originalResidualTower

local notation "t" => (fun _ : Fin 1 => s)
local notation "M" => multiHyperbolicSum D L t
local notation "R_L" => GroupAlgebra.carrier (L.geometricDilatationStage D mL)
local notation "R_M" => GroupAlgebra.carrier (geometricDilatationStage M D mM)

/-- On every residue scheme test, the whole isometry is the old
quotient action in the splitting and fixes the residual plane at its scale. -/
theorem hyperbolicResidueTestAction
    (hmM : (M).geometricDilatationStage_identityDefect D 0 ≤ mM)
    (X : Over (Spec (CommRingCat.of κ))) (p : X ⟶ L.componentResidueObject D mL) :
    let T := NaiveOrthogonal.globalRing X
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI := L.componentResidueRingAlgebra D mL
    letI := (M).componentResidueRingAlgebra D mM
    let pL := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
    let pM := NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X
      (p ≫ L.hyperbolicResidueExtension D s mL mM hmL)
    let oldAction (i : ℕ) := (L.residueQuadraticTestIsometry D mL hmL i pL).toLinearEquiv
    let newAction (i : ℕ) := ((M).residueQuadraticTestIsometry D mM hmM i pM).toLinearEquiv
    (∀ (i : ℕ) (hi : i ≠ s),
      let split := L.hyperbolicResidualTensorEquivOff D (T := T) s i hi
      (newAction i ≪≫ₗ split) = (split ≪≫ₗ oldAction i)) ∧
    (let split := L.hyperbolicResidualTensorEquivAt D (T := T) s
     (newAction s ≪≫ₗ split) =
       (split ≪≫ₗ (oldAction s).prodCongr (LinearEquiv.refl T (Fin 2 → T)))) := by
  let T := NaiveOrthogonal.globalRing X
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D mL
  letI := (M).componentResidueRingAlgebra D mM
  let pL := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
  let pM := NaiveOrthogonal.affineOverHomEquiv ((M).componentResidueRing D mM) X
    (p ≫ L.hyperbolicResidueExtension D s mL mM hmL)
  let uL := L.residueEvaluationCarrierHom D mL pL
  let uM := (M).residueEvaluationCarrierHom D mM pM
  letI : Algebra R_L T := uL.toRingHom.toAlgebra
  letI : IsScalarTower A R_L T := IsScalarTower.of_algebraMap_eq (fun a => (uL.commutes a).symm)
  letI : Algebra R_M T := uM.toRingHom.toAlgebra
  letI : IsScalarTower A R_M T := IsScalarTower.of_algebraMap_eq (fun a => (uM.commutes a).symm)
  letI := L.geometricDilatationStage_smooth_of_initial_le D mL hmL
  let q := L.universalPoint D mL
  have hL (i : ℕ) :
      L.receivingResidualTensorEquiv D mL hmL (T := T) i =
        L.changedResidualTensorEquiv D (T := T) i q :=
    L.receivingResidualTensorEquiv_eq_changed D mL hmL i
  have hM (i : ℕ) :
      (M).receivingResidualTensorEquiv D mM hmM (T := T) i =
        (M).changedResidualTensorEquiv D (T := T) i (L.hyperbolicNaivePoint D t q) :=
    L.hyperbolicReceivingResidualTensorEquiv D s mL mM hmL hmM i X p
  constructor
  · intro i hi
    apply LinearEquiv.ext
    intro z
    let split := L.hyperbolicResidualTensorEquivOff D (T := T) s i hi
    change split ((M).receivingResidualTensorEquiv D mM hmM i z) =
      L.receivingResidualTensorEquiv D mL hmL i (split z)
    rw [hM i, hL i]
    exact L.hyperbolicChangedResidual_action_off D s i hi q z
  · apply LinearEquiv.ext
    intro z
    let split := L.hyperbolicResidualTensorEquivAt D (T := T) s
    change split ((M).receivingResidualTensorEquiv D mM hmM s z) =
      (L.receivingResidualTensorEquiv D mL hmL s (split z).1, (split z).2)
    rw [hM s, hL s]
    exact L.hyperbolicChangedResidual_action_at D s q z

end LocalDensityMass.BasedLattice
