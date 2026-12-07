import LocalDensityMass.Foundations.CotangentTheory.AffineInvariantDifferential
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticDomainMapBasic
import LocalDensityMass.Lattice.HyperbolicResidueExtension

/-! Scalar transport of the target quotient action in Lemma
`lem:beta-hyperbolic-extension`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

local notation "t" => (fun _ : Fin 1 => s)
local notation "M" => multiHyperbolicSum D L t
local notation "R_L" => GroupAlgebra.carrier (L.geometricDilatationStage D mL)
local notation "R_M" => GroupAlgebra.carrier (BasedLattice.geometricDilatationStage M D mM)
local notation "e" => L.hyperbolicModelExtension D t mL mM hmL
local notation "f" => coordinates R_M e

/-- The target universal point specializes to the extension of the
source universal point over the stage. -/
theorem hyperbolicUniversalTargetPoint :
    ((M).universalPoint D mM).map (M).gram f =
      L.hyperbolicNaivePoint D t (L.universalPoint D mL) := by
  have hsource : L.stageNaivePoint D mL (𝟙 (affine (A := A) R_L)) =
      L.universalPoint D mL := by
    rw [stageNaivePoint, coordinates_identity, AlgHom.id_comp,
      universalPoint]
  have htarget : (M).stageNaivePoint D mM (𝟙 (affine (A := A) R_M)) =
      (M).universalPoint D mM := by
    rw [stageNaivePoint, coordinates_identity, AlgHom.id_comp,
      universalPoint]
  calc
    _ = (M).stageNaivePoint D mM (affineMap f ≫ 𝟙 (affine (A := A) R_M)) := by
      rw [(M).stageNaivePoint_comp D mM f, htarget] <;> rfl
    _ = (M).stageNaivePoint D mM (𝟙 (affine (A := A) R_L) ≫ e) := by
      rw [Category.comp_id, Category.id_comp, affineMap_coordinates]
    _ = _ := by
      rw [L.hyperbolicModelExtension_naivePoint D t mL mM hmL, hsource]

/-- On the same residue scheme test, the target receiving action can be
computed over the stage on the extended universal point. -/
theorem hyperbolicReceivingResidualTensorEquiv
    (hmM : (M).geometricDilatationStage_identityDefect D 0 ≤ mM) (i : ℕ)
    (X : Over (Spec (CommRingCat.of κ))) (p : X ⟶ L.componentResidueObject D mL) :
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
    (M).receivingResidualTensorEquiv D mM hmM i =
      (M).changedResidualTensorEquiv D (T := T) i
        (L.hyperbolicNaivePoint D t (L.universalPoint D mL)) := by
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
  letI := (M).geometricDilatationStage_smooth_of_initial_le D mM hmM
  have hf : (IsScalarTower.toAlgHom A R_L T).comp f = IsScalarTower.toAlgHom A R_M T := by
    change uL.comp f = uM
    exact (L.hyperbolicResidueExtension_evaluation D s mL mM hmL X p).symm
  change (M).receivingResidualTensorEquiv D mM hmM i = _
  rw [(M).receivingResidualTensorEquiv_eq_changed D mM hmM i,
    (M).changedResidualTensorEquiv_sourceMap D i f hf,
    L.hyperbolicUniversalTargetPoint D s mL mM hmL]

end LocalDensityMass.BasedLattice
