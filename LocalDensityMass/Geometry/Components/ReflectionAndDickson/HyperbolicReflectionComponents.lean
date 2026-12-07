import LocalDensityMass.Geometry.Components.ReflectionAndDickson.HyperbolicReflection
import LocalDensityMass.Geometry.Components.ComponentSchemes.HyperbolicComponentMap
import LocalDensityMass.Foundations.LatticeTheory.EvenIntegralWord
import LocalDensityMass.Geometry.Components.OddComponents.OddComponentBetaSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupSchemes.ResidueGroupCarrierOperationsBasic

/-! Compatibility of the reflection classes with the one-plane extension. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

private theorem integralResiduePoint_stage (m : ℕ)
    (g : NaiveOrthogonal.Point L.gram A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.integralResiduePoint D m g).left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A]
          κ ⊗[A] (L.geometricDilatationStage D m).carrier).toRingHom) =
      (affineMap (Algebra.ofId A κ) ≫ L.integralIsometryPointHom D m g).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  let R := (L.geometricDilatationStage D m).carrier
  let j : R →ₐ[A] κ ⊗[A] R := Algebra.TensorProduct.includeRight
  let ev := L.smoothResidueEvaluation D m (Algebra.ofId A κ) g
  let p := L.isometryAlgebraMap D m A g
  rw [L.integralIsometryPointHom_coordinates]
  change Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ Spec.map (CommRingCat.ofHom j.toRingHom) =
    Spec.map (CommRingCat.ofHom (Algebra.ofId A κ).toRingHom) ≫ Spec.map (CommRingCat.ofHom p.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : R →+* κ => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro r
  exact L.smoothResidueEvaluation_includeRight D m (Algebra.ofId A κ) g r

variable (s mL mM : ℕ)
variable (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)

local notation "t" => (fun _ : Fin 1 => s)
local notation "M" => multiHyperbolicSum D L t
local notation "terminalM" => geometricDilatationStage_identityDefect M D 0 ≤ mM
local notation "e" => L.hyperbolicModelExtension D t mL mM hmL
local notation "eκ" => L.hyperbolicResidueExtension D s mL mM hmL
local notation "extendComponent" => L.hyperbolicAmbientComponentMap D s mL mM hmL
local notation "aₗ" => L.residueComponentGroupMap D mL
local notation "aₘ" => residueComponentGroupMap (n := n + 2 * 1) M D mM

/-- Equality of the integral lifts gives equality of their whole residue points. -/
private theorem hyperbolicIntegralResiduePoint_extension
    (gL : NaiveOrthogonal.Point L.gram A) (gM : NaiveOrthogonal.Point (M).gram A)
    (h : L.integralIsometryPointHom D mL gL ≫ e =
      (M).integralIsometryPointHom D mM gM) :
    L.integralResiduePoint D mL gL ≫ eκ =
      (M).integralResiduePoint D mM gM := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ κ := IsScalarTower.of_algebraMap_eq (fun _ => by simp)
  letI := componentResidueRingAlgebra (n := n + 2 * 1) M D mM
  let Rₗ := (L.geometricDilatationStage D mL).carrier
  let Rₘ := ((M).geometricDilatationStage D mM).carrier
  let jₗ : Rₗ →ₐ[A] κ ⊗[A] Rₗ := Algebra.TensorProduct.includeRight
  let jₘ : Rₘ →ₐ[A] κ ⊗[A] Rₘ := Algebra.TensorProduct.includeRight
  let pₗ := L.integralResiduePoint D mL gL
  let B := (M).componentResidueRing D mM
  let pₘ : affine (A := κ) κ ⟶ affine (A := κ) B := (M).integralResiduePoint D mM gM
  let q : affine (A := κ) κ ⟶ affine (A := κ) B := pₗ ≫ eκ
  let reduce := affineMap (Algebra.ofId A κ)
  have he : q.left ≫ Spec.map (CommRingCat.ofHom jₘ.toRingHom) =
      pₘ.left ≫ Spec.map (CommRingCat.ofHom jₘ.toRingHom) := by
    calc
      _ = pₗ.left ≫ ((eκ).left ≫ Spec.map (CommRingCat.ofHom jₘ.toRingHom)) := Category.assoc _ _ _
      _ = pₗ.left ≫ (Spec.map (CommRingCat.ofHom jₗ.toRingHom) ≫ (e).left) :=
        congrArg (pₗ.left ≫ ·) (L.hyperbolicResidueExtension_stage D s mL mM hmL)
      _ = (pₗ.left ≫ Spec.map (CommRingCat.ofHom jₗ.toRingHom)) ≫ (e).left :=
        (Category.assoc _ _ _).symm
      _ = (reduce ≫ L.integralIsometryPointHom D mL gL).left ≫ (e).left := by
        rw [L.integralResiduePoint_stage D mL gL]
      _ = (reduce ≫ (M).integralIsometryPointHom D mM gM).left := by
        change ((reduce ≫ L.integralIsometryPointHom D mL gL) ≫ e).left = _
        rw [Category.assoc, h]
      _ = _ := ((M).integralResiduePoint_stage D mM gM).symm
  have hq := congrArg (fun f => f.left) (affineMap_coordinates B q)
  have hp := congrArg (fun f => f.left) (affineMap_coordinates B pₘ)
  rw [← hq, ← hp] at he
  change Spec.map (CommRingCat.ofHom (coordinates B q).toRingHom) ≫
      Spec.map (CommRingCat.ofHom jₘ.toRingHom) =
    Spec.map (CommRingCat.ofHom (coordinates B pₘ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom jₘ.toRingHom) at he
  rw [← Spec.map_comp, ← Spec.map_comp] at he
  have he' := Spec.map_injective he
  apply (coordinatesEquiv B).injective
  apply residueEvaluationCarrierHom_injective (n := n + 2 * 1) M D mM (T := κ)
  apply AlgHom.ext
  intro r
  rw [(M).residueEvaluationCarrierHom_apply, (M).residueEvaluationCarrierHom_apply]
  exact congrArg (fun f : CommRingCat.of Rₘ ⟶ CommRingCat.of κ => f r) he'

variable (i : ℕ) (v : L.normLattice D.uniformizer i)
  (hv : IsUnit (L.integralQValue D.uniformizer i v))

local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible.ne_zero
local notation "vₘ" => L.hyperbolicReflectionVector D s i v
local notation "hvₘ" => L.hyperbolicReflection_unit D s i v hv
local notation "rₗ" => L.integralReflectionNaivePoint π i hπ v hv
local notation "rₘ" => integralReflectionNaivePoint (n := n + 2 * 1) M π i hπ vₘ hvₘ

/-- The residue extension carries the whole reduction of the reflection. -/
theorem hyperbolicReflection_residuePoint :
    L.integralResiduePoint D mL rₗ ≫ eκ =
      (M).integralResiduePoint D mM rₘ :=
  L.hyperbolicIntegralResiduePoint_extension D s mL mM hmL rₗ rₘ
    (L.hyperbolicReflection_integralLift D s i v hv mL mM hmL)

include v hv in
/-- The ambient component map sends the reflection class to its class on the sum. -/
theorem hyperbolicReflection_ambientComponent (hmM : terminalM)
    (hiL : i ∈ L.residualIndices D) (hiM : i ∈ (M).residualIndices D) :
    L.constantRationalLabelPoint D mL hmL
        (L.reflectionComponentElement D mL i hiL) ≫ extendComponent =
      (M).constantRationalLabelPoint D mM hmM
        ((M).reflectionComponentElement D mM i hiM) := by
  have hL := (L.integralResiduePoint_component D mL hmL rₗ).trans
    (congrArg (L.constantRationalLabelPoint D mL hmL)
      (L.integralIsometryComponentHom_reflection D mL i v hv))
  have hM := ((M).integralResiduePoint_component D mM hmM rₘ).trans
    (congrArg ((M).constantRationalLabelPoint D mM hmM)
      ((M).integralIsometryComponentHom_reflection D mM i vₘ hvₘ))
  rw [← hL, ← hM, Category.assoc, L.hyperbolicAmbientComponentMap_triangle D s mL mM hmL,
    ← Category.assoc, L.hyperbolicReflection_residuePoint D s mL mM hmL i v hv]

/-- The odd index on the lattice gives the same index on the sum. -/
def hyperbolicOddIndex (j : ↥(L.oddResidualIndices D)) : ↥((M).oddResidualIndices D) :=
  ⟨j.val, (hyperbolicOnePlane_oddResidualIndices D L s).symm ▸ j.property⟩

variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
variable (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

local notation "bₗ" => L.reducedKernelComponentsToAmbient D mL hmL
local notation "bₘ" h:max => reducedKernelComponentsToAmbient (n := n + 2 * 1) M D mM h
local notation "mapComponents" h:max => L.hyperbolicReducedKernelComponentMap D s mL mM hmL h

/-- The reduced-kernel scheme map sends each odd reflection point to
the odd reflection point at the same index on the sum. -/
theorem hyperbolicOddComponentPoint (hmM : terminalM) (j : ↥(L.oddResidualIndices D)) :
    L.oddUComponentPointOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j ≫ mapComponents hmM =
      (M).oddUComponentPointOfSmoothnessAndCentre D mM hmM Smoothness ReductiveGroups
        (L.hyperbolicOddIndex D s j) := by
  let jₘ := L.hyperbolicOddIndex D s j
  have hiL := (Finset.mem_filter.mp j.property).1
  have hiM := (Finset.mem_filter.mp jₘ.property).1
  obtain ⟨v, hv⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D j.val hiL
  letI := reducedKernelComponentsToAmbient_closed_of_smoothness_and_centre (n := n + 2 * 1) M D mM hmM Smoothness ReductiveGroups
  letI : Mono (bₘ hmM) := Over.mono_of_mono_left _
  apply (cancel_mono (bₘ hmM)).mp
  rw [Category.assoc, L.hyperbolicComponentMap_square D s mL mM hmL hmM, ← Category.assoc,
    L.oddUComponentPoint_triangle_of_smoothness_and_centre D mL hmL Smoothness ReductiveGroups j,
    oddUComponentPoint_triangle_of_smoothness_and_centre (n := n + 2 * 1) M D mM hmM Smoothness ReductiveGroups jₘ]
  exact L.hyperbolicReflection_ambientComponent D s mL mM hmL j.val v hv hmM hiL hiM

attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaPiUGroup nativeOddBetaLabelsGroup

local notation "Labelsₗ" =>
  ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D mL hmL)
local notation "Labelsₘ" h:max =>
  ComponentGalois.Labels (K := AlgebraicClosure κ)
    (residualReducedKernelObject (n := n + 2 * 1) M D mM h)

include Smoothness ReductiveGroups in
/-- The reduced-kernel map on the geometric labels, using the
existing identification of these labels with the rational component points. -/
def hyperbolicComponentLabelHom (hmM : terminalM) : Labelsₗ →* Labelsₘ hmM := by
  let eₗ := L.uComponentRationalEquivOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups
  let eₘ := uComponentRationalEquivOfSmoothnessAndCentre (n := n + 2 * 1) M D mM hmM Smoothness ReductiveGroups
  letI := L.hyperbolicReducedKernelComponentMap_isMonHom D s mL mM hmL hmM
  exact eₘ.symm.toMonoidHom.comp
    ((GroupSchemeKernel.pointHom (mapComponents hmM) (affine (A := κ) κ)).comp eₗ.toMonoidHom)

/-- The induced geometric component homomorphism carries each c_i(L)
to the c_i(M) at the same odd index. -/
theorem hyperbolicOddComponentLabel (hmM : terminalM) (j : ↥(L.oddResidualIndices D)) :
    L.hyperbolicComponentLabelHom D s mL mM hmL Smoothness ReductiveGroups hmM
      (L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j) =
        (M).oddUComponentLabelOfSmoothnessAndCentre D mM hmM Smoothness ReductiveGroups
          (L.hyperbolicOddIndex D s j) := by
  let eₘ := uComponentRationalEquivOfSmoothnessAndCentre (n := n + 2 * 1) M D mM hmM Smoothness ReductiveGroups
  apply eₘ.injective
  change eₘ (eₘ.symm ((L.uComponentRationalEquivOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups)
      (L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL Smoothness ReductiveGroups j) ≫ mapComponents hmM)) = _
  rw [MulEquiv.apply_symm_apply, L.oddUComponentLabel_value_of_smoothness_and_centre D mL hmL Smoothness ReductiveGroups j,
    L.hyperbolicOddComponentPoint D s mL mM hmL Smoothness ReductiveGroups hmM j]
  exact (oddUComponentLabel_value_of_smoothness_and_centre
    (n := n + 2 * 1) M D mM hmM Smoothness ReductiveGroups (L.hyperbolicOddIndex D s j)).symm

end LocalDensityMass.BasedLattice
