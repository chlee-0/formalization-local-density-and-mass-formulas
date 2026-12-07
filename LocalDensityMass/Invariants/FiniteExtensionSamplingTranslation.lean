import LocalDensityMass.Invariants.FiniteExtensionGlobalSampling
import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Left translation of the whole Cho sampling sums and their continuous limits. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace LocalDensityMass.Manuscript.Section07

/-- An equivariant translation preserves the reduction uniformity and reindexes
both the finite sampling sums and the common continuous-test limits. -/
def ReductionSamplingTranslation {X : Type*} {Q : ℕ → Type*} [∀ k, Fintype (Q k)]
    (rho : ∀ k, X → Q k) (e : X ≃ X) (eQ : ∀ k, Q k ≃ Q k) (weight : ℕ → ℝ) : Prop :=
  let uX := reductionUniformSpace rho
  let Sample (k : ℕ) := {a : Q k → X // ∀ p, rho k (a p) = p}
  let value (f : X → ℝ) (k : ℕ) (a : Sample k) := (∑ p : Q k, f (a.val p)) / weight k
  Nonempty (∀ k, Sample k) ∧
    (∃ t : @UniformEquiv X X uX uX, t.toEquiv = e) ∧
    (∀ k (a : Sample k), ∃ b : Sample k,
      (∀ p, b.val p = e (a.val ((eQ k).symm p))) ∧
      ∀ f : X → ℝ, value (f ∘ e) k a = value f k b) ∧
    ∀ (f : X → ℝ), @Continuous X ℝ uX.toTopologicalSpace inferInstance f →
      ∃ l : ℝ, ∀ a : ∀ k, Sample k,
        Tendsto (fun k => value f k (a k)) atTop (𝓝 l) ∧
        Tendsto (fun k => value (f ∘ e) k (a k)) atTop (𝓝 l)

theorem reductionSamplingTranslation {X : Type*} {Q : ℕ → Type*} [∀ k, Fintype (Q k)]
    (rho : ∀ k, X → Q k) (e : X ≃ X) (eQ : ∀ k, Q k ≃ Q k) (weight : ℕ → ℝ)
    (hComm : ∀ k x, rho k (e x) = eQ k (rho k x))
    (hSamples : Nonempty (∀ k, {a : Q k → X // ∀ p, rho k (a p) = p}))
    (hLimit :
      let uX := reductionUniformSpace rho
      let Sample (k : ℕ) := {a : Q k → X // ∀ p, rho k (a p) = p}
      ∀ (f : X → ℝ), @Continuous X ℝ uX.toTopologicalSpace inferInstance f →
        ∃ l : ℝ, ∀ a : ∀ k, Sample k,
          Tendsto (fun k => (∑ p : Q k, f ((a k).val p)) / weight k) atTop (𝓝 l)) :
    ReductionSamplingTranslation rho e eQ weight := by
  dsimp only [ReductionSamplingTranslation]
  let Sample (k : ℕ) := {a : Q k → X // ∀ p, rho k (a p) = p}
  let translate (k : ℕ) (a : Sample k) : Sample k :=
    ⟨fun p => e (a.val ((eQ k).symm p)), fun p => by
      rw [hComm, a.property, Equiv.apply_symm_apply]⟩
  have hValue (k : ℕ) (a : Sample k) (f : X → ℝ) :
      (∑ p : Q k, f (e (a.val p))) / weight k =
        (∑ p : Q k, f ((translate k a).val p)) / weight k := by
    apply congrArg (fun s : ℝ => s / weight k)
    exact ((eQ k).symm.sum_comp (fun p => f (e (a.val p)))).symm
  have hKernel (k : ℕ) (x y : X) : rho k x = rho k y ↔ rho k (e x) = rho k (e y) := by
    rw [hComm, hComm]
    exact (eQ k).injective.eq_iff.symm
  refine ⟨hSamples, ⟨reductionUniformEquiv rho rho e hKernel, rfl⟩,
    fun k a => ⟨translate k a, fun _ => rfl, hValue k a⟩, ?_⟩
  intro f hf
  obtain ⟨l, hl⟩ := hLimit f hf
  refine ⟨l, fun a => ⟨hl a, ?_⟩⟩
  exact (hl (fun k => translate k (a k))).congr'
    (Eventually.of_forall fun k => (hValue k (a k) f).symm)

/-- Conjugating left multiplication by point equivalences commutes with
any homomorphism that represents the reduction. -/
theorem reduction_conjugated_mulLeft {H K X Y : Type*} [Group H] [Group K]
    (a : H ≃ X) (b : K ≃ Y) (r : H →* K) (rho : X → Y)
    (h : ∀ x, rho (a x) = b (r x)) (g : H) (x : X) :
    rho ((a.symm.trans ((Equiv.mulLeft g).trans a)) x) =
      (b.symm.trans ((Equiv.mulLeft (r g)).trans b)) (rho x) := by
  change rho (a (g * a.symm x)) = b (r g * b.symm (rho x))
  have hx : rho x = b (r (a.symm x)) := by simpa using h (a.symm x)
  rw [h, map_mul, hx, Equiv.symm_apply_apply]

end LocalDensityMass.Manuscript.Section07

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace LocalDensityMass.FiniteExtension

open AffineEtaleReduction LocalDensityMass.Manuscript.Section07

attribute [local instance] Over.cartesianMonoidalCategory

universe uC

local instance finiteExtensionSamplingTranslationInst1 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uC) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance finiteExtensionSamplingTranslationInst2 : CharZero F := charZero F
local instance finiteExtensionSamplingTranslationInst3 : NontriviallyNormedField F := normedFieldStructure F
local instance finiteExtensionSamplingTranslationInst4 : IsUltrametricDist F := ultrametric F
local instance finiteExtensionSamplingTranslationInst5 : ProperSpace F := proper F
local instance finiteExtensionSamplingTranslationInst6 : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance finiteExtensionSamplingTranslationInst7 : Fintype (Residue F) := residueFintype F
local instance finiteExtensionSamplingTranslationInst8 : CharP (Residue F) 2 := residue_charTwo F
local instance finiteExtensionSamplingTranslationInst9 : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- The terminal-stage group left translation preserves the whole
Cho sampling limit, with the same finite weights at every positive depth. -/
theorem finiteExtension_Cylinder_samplingTranslation :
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
      letI : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
      letI : ∀ k, Fintype (Q k) := fun _ => Fintype.ofFinite _
      ∀ g : Point A,
        let translate := (e A).symm.trans ((Equiv.mulLeft g).trans (e A))
        let translateQ (k : ℕ) :=
          (e (R (k + 1))).symm.trans
            ((Equiv.mulLeft (pointsMap B (red (k + 1)) g)).trans (e (R (k + 1))))
        let d := n * (n - 1) / 2
        let q := (Nat.card (Residue F) : ℝ)
        ReductionSamplingTranslation rho translate translateQ (fun k => q ^ ((k + 1) * d)) := by
  intro D A C B R red hm Point e rho Q g translate translateQ d q
  let : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : ∀ k, Fintype (Q k) := fun _ => Fintype.ofFinite _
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
  have hGlobal := finiteExtension_Cylinder_globalSampling F L m hm
  exact reductionSamplingTranslation rho translate translateQ (fun k => q ^ ((k + 1) * d))
    hComm hGlobal.1 hGlobal.2.1

end LocalDensityMass.FiniteExtension
