import LocalDensityMass.Invariants.HyperbolicBlockActionTransport
import LocalDensityMass.Invariants.HyperbolicGroupTransport
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticDomainMapBasic
import LocalDensityMass.Lattice.HyperbolicResidueExtension

/-! Residue-stage evaluations under integral transport and ordered extension. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n m : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) {M : BasedLattice A F m}

section

variable (e : L.IntegralIsometry M) (mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
variable (hmM : M.geometricDilatationStage_identityDefect D 0 ≤ mM)
variable (X : Over (Spec (CommRingCat.of κ)))
variable (p : X ⟶ L.componentResidueObject D mL)

set_option maxHeartbeats 600000 in
/-- Isolate the residue composition before asking for affine coordinates. -/
private def residueTransportPoint : X ⟶ M.componentResidueObject D mM :=
  let q : L.componentResidueObject D mL ⟶ M.componentResidueObject D mM :=
    (integralIsometry_residueIso (M := M) D L e mL mM hmL hmM).hom
  p ≫ q

set_option maxHeartbeats 600000 in
/-- Isolate the affine evaluation with the literal residue scalars in scope. -/
private def residueTransportPointCoordinates :
    letI := M.componentResidueRingAlgebra D mM
    M.componentResidueRing D mM →ₐ[κ] NaiveOrthogonal.globalRing X := by
  letI := M.componentResidueRingAlgebra D mM
  let q : X ⟶ M.componentResidueObject D mM :=
    residueTransportPoint D L e mL mM hmL hmM X p
  exact NaiveOrthogonal.affineOverHomEquiv (A := κ) (M.componentResidueRing D mM) X q

end

local notation "Stage(" K ", " j ")" => affine (A := A) (GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j))
local notation "Res(" K ", " j ")" => BasedLattice.componentResidueObject K D j
local notation "Bound(" K ", " j ")" => BasedLattice.geometricDilatationStage_identityDefect K D 0 ≤ j
local notation "Reduction" => Spec.map (CommRingCat.ofHom D.reduction)

section Isometry

variable (e : L.IntegralIsometry M)
variable (mL mM : ℕ)
  (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
  (hmM : M.geometricDilatationStage_identityDefect D 0 ≤ mM)

local notation "R_L" => GroupAlgebra.carrier (L.geometricDilatationStage D mL)
local notation "R_M" => GroupAlgebra.carrier (M.geometricDilatationStage D mM)
local notation "stageMap" => integralIsometry_stageHom (M := M) D L e mL mM hmL
local notation "residueMap" => Iso.hom (integralIsometry_residueIso (M := M) D L e mL mM hmL hmM)

/-- The stage map in affine coordinates, with its two rings fixed. -/
private def residueStageCoordinates : R_M →ₐ[A] R_L :=
  coordinates (A := A) (T := R_L) R_M stageMap

set_option maxHeartbeats 600000 in
/-- Every residue test evaluates the target stage by precomposing the source
evaluation with the coordinate hom of the integral conjugation. -/
theorem integralIsometry_residueIso_evaluation
    (X : Over (Spec (CommRingCat.of κ))) (p : X ⟶ L.componentResidueObject D mL) :
    letI : Algebra A (NaiveOrthogonal.globalRing X) :=
      ((algebraMap κ (NaiveOrthogonal.globalRing X)).comp D.reduction).toAlgebra
    letI := L.componentResidueRingAlgebra D mL
    letI := (M).componentResidueRingAlgebra D mM
    let f_L := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
    let f_M := residueTransportPointCoordinates D L e mL mM hmL hmM X p
    (M).residueEvaluationCarrierHom D mM f_M =
      (L.residueEvaluationCarrierHom D mL f_L).comp (residueStageCoordinates (M := M) D L e mL mM hmL) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (NaiveOrthogonal.globalRing X) :=
    ((algebraMap κ (NaiveOrthogonal.globalRing X)).comp D.reduction).toAlgebra
  letI := L.componentResidueRingAlgebra D mL
  letI := (M).componentResidueRingAlgebra D mM
  let eκ : Res(L, mL) ⟶ Res(M, mM) := residueMap
  let q : X ⟶ Res(M, mM) := residueTransportPoint D L e mL mM hmL hmM X p
  let f_L := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
  let f_M := residueTransportPointCoordinates D L e mL mM hmL hmM X p
  let j_L : R_L →ₐ[A] κ ⊗[A] R_L := Algebra.TensorProduct.includeRight
  let j_M : R_M →ₐ[A] κ ⊗[A] R_M := Algebra.TensorProduct.includeRight
  let f := residueStageCoordinates (M := M) D L e mL mM hmL
  have h : q.left ≫ Spec.map (CommRingCat.ofHom j_M.toRingHom) =
      (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
    have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = (stageMap).left :=
      congrArg (fun g => g.left) (affineMap_coordinates R_M stageMap)
    calc
      _ = p.left ≫ (eκ.left ≫ Spec.map (CommRingCat.ofHom j_M.toRingHom)) :=
        Category.assoc _ _ _
      _ = p.left ≫ (Spec.map (CommRingCat.ofHom j_L.toRingHom) ≫ (stageMap).left) :=
        congrArg (fun a => p.left ≫ a)
          (integralIsometry_residueIso_stage (M := M) D L e mL mM hmL hmM)
      _ = (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫ (stageMap).left :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun a => (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom)) ≫ a)
        hf.symm
  have h_M := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_M)
    (CommRingCat.of (κ ⊗[A] R_M)) q.left (CommRingCat.ofHom j_M.toRingHom)
  have h_L := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_L)
    (CommRingCat.of (κ ⊗[A] R_L)) p.left (CommRingCat.ofHom j_L.toRingHom)
  have h_f := NaiveOrthogonal.globalHomEquiv_spec_comp X.left (CommRingCat.of R_M)
    (CommRingCat.of R_L) (p.left ≫ Spec.map (CommRingCat.ofHom j_L.toRingHom))
    (CommRingCat.ofHom f.toRingHom)
  have h_eval := h_M.symm.trans
    ((congrArg (NaiveOrthogonal.globalHomEquiv X.left (CommRingCat.of R_M)) h).trans
      (h_f.trans (congrArg (fun a => CommRingCat.ofHom f.toRingHom ≫ a) h_L)))
  apply AlgHom.ext
  intro r
  calc
    (M).residueEvaluationCarrierHom D mM f_M r = f_M (j_M r) :=
      (M).residueEvaluationCarrierHom_apply D mM f_M r
    _ = f_L (j_L (f r)) :=
      congrArg (fun g : CommRingCat.of R_M ⟶ NaiveOrthogonal.globalRing X => g r) h_eval
    _ = L.residueEvaluationCarrierHom D mL f_L (f r) :=
      (L.residueEvaluationCarrierHom_apply D mL f_L (f r)).symm

attribute [local instance] originalResidualModule originalResidualTower

set_option maxHeartbeats 1000000 in
/-- The quadratic test actions on both residue objects are intertwined at every index. -/
theorem integralIsometry_residueIso_testAction (i : ℕ)
    (X : Over (Spec (CommRingCat.of κ))) (p : X ⟶ Res(L, mL)) :
    let T := NaiveOrthogonal.globalRing X
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D mL
    letI := M.componentResidueRingAlgebra D mM
    let pL := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
    let pM := residueTransportPointCoordinates D L e mL mM hmL hmM X p
    let b : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] M.Residual D i) :=
      (e.residualEquiv D i).baseChange κ T _ _
    let gL : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] L.Residual D i) :=
      (L.residueQuadraticTestIsometry D mL hmL i pL).toLinearEquiv
    let gM : (T ⊗[κ] M.Residual D i) ≃ₗ[T] (T ⊗[κ] M.Residual D i) :=
      (M.residueQuadraticTestIsometry D mM hmM i pM).toLinearEquiv
    ∀ z : T ⊗[κ] L.Residual D i, gM (b z) = b (gL z) := by
  let T := NaiveOrthogonal.globalRing X
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D mL
  letI := M.componentResidueRingAlgebra D mM
  let pL := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D mL) X p
  let pM := residueTransportPointCoordinates D L e mL mM hmL hmM X p
  let f := residueStageCoordinates (M := M) D L e mL mM hmL
  let uL := L.residueEvaluationCarrierHom D mL pL
  let uM := M.residueEvaluationCarrierHom D mM pM
  letI : Algebra R_L T := uL.toRingHom.toAlgebra
  letI : IsScalarTower A R_L T := IsScalarTower.of_algebraMap_eq (fun a => (uL.commutes a).symm)
  letI : Algebra R_M T := uM.toRingHom.toAlgebra
  letI : IsScalarTower A R_M T := IsScalarTower.of_algebraMap_eq (fun a => (uM.commutes a).symm)
  letI := L.geometricDilatationStage_smooth_of_initial_le D mL hmL
  letI := M.geometricDilatationStage_smooth_of_initial_le D mM hmM
  have hf : (IsScalarTower.toAlgHom A R_L T).comp f = IsScalarTower.toAlgHom A R_M T := by
    change uL.comp f = uM
    exact (integralIsometry_residueIso_evaluation D L e mL mM hmL hmM X p).symm
  have hp : NaiveOrthogonal.Point.map M.gram f (M.universalPoint D mM) =
      integralIsometry_naivePoint e (L.universalPoint D mL) :=
    integralIsometry_stageUniversalPoint (M := M) D e mL mM hmL
  have hM := M.receivingResidualTensorEquiv_eq_changed D mM hmM i (T := T)
  have hL := L.receivingResidualTensorEquiv_eq_changed D mL hmL i (T := T)
  have hC := M.changedResidualTensorEquiv_sourceMap D i f hf (M.universalPoint D mM)
  let b : (T ⊗[κ] L.Residual D i) ≃ₗ[T] (T ⊗[κ] M.Residual D i) :=
    (e.residualEquiv D i).baseChange κ T _ _
  change ∀ z : T ⊗[κ] L.Residual D i,
    M.receivingResidualTensorEquiv D mM hmM i (b z) =
      b (L.receivingResidualTensorEquiv D mL hmL i z)
  intro z
  rw [hM, hL, hC, hp]
  exact integralIsometry_receivingResidualAction (M := M) D e i (L.universalPoint D mL) z

set_option maxHeartbeats 600000 in
/-- The inverse residue arrow specializes the inverse integral isometry. -/
theorem integralIsometry_residueIso_inv :
    let forward : Res(L, mL) ≅ Res(M, mM) :=
      integralIsometry_residueIso (M := M) D L e mL mM hmL hmM
    let reverse : Res(M, mM) ≅ Res(L, mL) :=
      integralIsometry_residueIso (M := L) D M e.symm mM mL hmM hmL
    forward.inv = reverse.hom := by
  let b := (M.componentResidueGroupIso D mM).inv
  let h := (Over.pullback Reduction).map (integralIsometry_stageHom (M := L) D M e.symm mM mL hmM)
  let a := (L.componentResidueGroupIso D mL).hom
  change (b ≫ h) ≫ a = b ≫ h ≫ a
  exact Category.assoc _ _ _

end Isometry

/-- The residue arrow from any ordered family of integral planes. -/
def hyperbolicFamily_residueExtension {k : ℕ} (t : Fin k → ℕ) (i j : ℕ)
    (hi : Bound(L, i)) : Res(L, i) ⟶ Res(multiHyperbolicSum D L t, j) :=
  (L.componentResidueGroupIso D i).inv ≫
    (Over.pullback Reduction).map (L.hyperbolicModelExtension D t i j hi) ≫
    ((multiHyperbolicSum D L t).componentResidueGroupIso D j).hom

end LocalDensityMass.Manuscript.Section07
