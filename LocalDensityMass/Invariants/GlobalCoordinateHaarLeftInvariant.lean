import LocalDensityMass.Invariants.GlobalCoordinateHaarMeasure
import LocalDensityMass.Invariants.FiniteExtensionSamplingTranslation

/-! Left invariance of the finite Borel measure on the Cho model. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LocalDensityMass.Manuscript.Section07

/-- A reduction-equivariant bijection preserves a Borel measure uniquely
determined by masses that are constant on the cylinders of each depth. -/
theorem reductionMeasurePreserving {X : Type*} {Q : ℕ → Type*} [∀ k, Finite (Q k)]
    (rho : ∀ k, X → Q k) (e : X ≃ X) (eQ : ∀ k, Q k ≃ Q k)
    (hComm : ∀ k x, rho k (e x) = eQ k (rho k x))
    (nested : ∀ j k, j ≤ k → ∀ x y, rho k x = rho k y → rho j x = rho j y) :
    letI : UniformSpace X := reductionUniformSpace rho
    letI : MeasurableSpace X := borel X
    ∀ (ν : Measure X) (mass : ℕ → ℝ≥0∞),
      (∀ k p, ν {x | rho k x = p} = mass k) →
      (∀ τ : Measure X, (∀ k p, τ {x | rho k x = p} = mass k) → τ = ν) →
      MeasurePreserving e ν ν := by
  classical
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro ν mass hMass hUnique
  have hKernel (k : ℕ) (x y : X) : rho k x = rho k y ↔ rho k (e x) = rho k (e y) := by
    rw [hComm, hComm]
    exact (eQ k).injective.eq_iff.symm
  have hMeas : Measurable e :=
    (reductionUniformEquiv rho rho e hKernel).continuous.measurable
  obtain ⟨hBasis, _, _⟩ := reductionCylinders_borel rho nested
  refine ⟨hMeas, hUnique (Measure.map e ν) ?_⟩
  intro k p
  have hCylinder : MeasurableSet {x | rho k x = p} :=
    (hBasis.isOpen ⟨⟨k, p⟩, rfl⟩).measurableSet
  have hPreimage : e ⁻¹' {x | rho k x = p} = {x | rho k x = (eQ k).symm p} := by
    ext x
    change rho k (e x) = p ↔ rho k x = (eQ k).symm p
    rw [hComm, ← Equiv.eq_symm_apply]
  rw [Measure.map_apply hMeas hCylinder, hPreimage, hMass]

end LocalDensityMass.Manuscript.Section07

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal

namespace LocalDensityMass.FiniteExtension

open AffineEtaleReduction LocalDensityMass.Manuscript.Section07

attribute [local instance] Over.cartesianMonoidalCategory

universe uC

local instance choHaarLeft_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uC) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance choHaarLeft_charZero : CharZero F := charZero F
local instance choHaarLeft_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance choHaarLeft_ultrametric : IsUltrametricDist F := ultrametric F
local instance choHaarLeft_proper : ProperSpace F := proper F
local instance choHaarLeft_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance choHaarLeft_residueFintype : Fintype (Residue F) := residueFintype F
local instance choHaarLeft_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance choHaarLeft_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- Left translation at the terminal stage preserves the unique Cho Borel measure. -/
theorem finiteExtension_GlobalCoordinateHaarLeftInvariant :
    let D := base F
    let A := Integers F
    let C := L.wholeRhoFibreRing D
    let B := (L.geometricDilatationStage D m).carrier
    let R := CongruenceRing D.uniformizer
    let red (r : ℕ) := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    ∀ hm : L.geometricDilatationStage_identityDefect D 0 ≤ m,
      let Point (T : Type uC) [CommRing T] [Algebra A T] :=
        affine (A := A) T ⟶ affine (A := A) B
      let e (T : Type uC) [CommRing T] [Algebra A T] : Point T ≃ (C →ₐ[A] T) :=
        (coordinatesEquiv B).trans (L.densityStagePointEquiv D m hm T).symm
      letI : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
      let rho (k : ℕ) (x : C →ₐ[A] A) := (red (k + 1)).comp x
      let Q (k : ℕ) := C →ₐ[A] R (k + 1)
      let X := C →ₐ[A] A
      letI : UniformSpace X := reductionUniformSpace rho
      letI : MeasurableSpace X := borel X
      let d := n * (n - 1) / 2
      let q := (Nat.card (Residue F) : ℝ)
      let Prescribed (τ : Measure X) := ∀ (k : ℕ) (p : Q k),
        τ {x | rho k x = p} = ENNReal.ofReal ((q ^ ((k + 1) * d))⁻¹)
      ∃ ν : Measure X, IsFiniteMeasure ν ∧ Prescribed ν ∧
        (∀ τ : Measure X, Prescribed τ → τ = ν) ∧
        ∀ g : Point A, MeasurePreserving ((e A).symm.trans ((Equiv.mulLeft g).trans (e A))) ν ν := by
  intro D A C B R red hm Point e rho Q X d q Prescribed
  let : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  obtain ⟨_, _, hFinite, hMass, _, hUnique⟩ :=
    finiteExtension_GlobalCoordinateHaarMeasure F L m hm
  refine ⟨_, hFinite, hMass, hUnique, ?_⟩
  intro g
  let translate := (e A).symm.trans ((Equiv.mulLeft g).trans (e A))
  let translateQ (k : ℕ) :=
    (e (R (k + 1))).symm.trans
      ((Equiv.mulLeft (pointsMap B (red (k + 1)) g)).trans (e (R (k + 1))))
  have hNatural (k : ℕ) (x : Point A) :
      rho k (e A x) = e (R (k + 1)) (pointsMap B (red (k + 1)) x) := by
    let E := L.densityStagePointEquiv D m hm (R (k + 1))
    apply E.injective
    change E ((red (k + 1)).comp
      ((L.densityStagePointEquiv D m hm A).symm (coordinates B x))) =
        E (E.symm (coordinates B (affineMap (red (k + 1)) ≫ x)))
    rw [Equiv.apply_symm_apply, L.density_StagePointEquiv_comp,
      Equiv.apply_symm_apply, coordinates_comp]
  have hComm (k : ℕ) (x : C →ₐ[A] A) : rho k (translate x) = translateQ k (rho k x) :=
    reduction_conjugated_mulLeft (e A) (e (R (k + 1))) (pointsMap B (red (k + 1)))
      (rho k) (hNatural k) g x
  let s := D.densityQuotientReductionLE
  have reduce (j k : ℕ) (h : j ≤ k) (x : X) :
      (s (j + 1) (k + 1) (Nat.succ_le_succ h)).comp (rho k x) = rho j x :=
    AlgHom.ext fun _ => rfl
  have nested (j k : ℕ) (h : j ≤ k) (x y : X) (hxy : rho k x = rho k y) :
      rho j x = rho j y := by
    rw [← reduce j k h x, ← reduce j k h y, hxy]
  exact reductionMeasurePreserving rho translate translateQ hComm nested _ _ hMass hUnique

end LocalDensityMass.FiniteExtension
