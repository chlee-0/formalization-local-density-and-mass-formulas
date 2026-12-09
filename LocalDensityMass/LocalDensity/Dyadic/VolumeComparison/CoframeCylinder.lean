import LocalDensityMass.Invariants.CylinderFiniteParameters
import LocalDensityMass.Invariants.CylinderBorelMeasure
import LocalDensityMass.Invariants.FiniteExtensionCoordinateHaar
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramCongruenceTopology
import LocalDensityMass.Manuscript.Section08.LocalDensityInvariants

/-! Centered coordinates on the Cho cylinder in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Section07 Set TopologicalSpace

universe u

local instance choCoframeCylinderPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choCoframeCylinderCharZero : CharZero K := charZero K
local instance choCoframeCylinderNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choCoframeCylinderUltrametric : IsUltrametricDist K := ultrametric K
local instance choCoframeCylinderProper : ProperSpace K := proper K
local instance choCoframeCylinderDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choCoframeCylinderFintype : Fintype (Residue K) := residueFintype K
local instance choCoframeCylinderCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choCoframeCylinderCompact : CompactSpace (Integers K) :=
  NormedDyadicField.integer_compact K
local instance choCoframeCylinderComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
private abbrev cylinderCoordinateReduction (r : ℕ) : A →+* R r :=
  Ideal.Quotient.mk (Ideal.span {(DyadicBase.uniformizer D) ^ r})

local instance choCoframeCylinderMeas : MeasurableSpace X := choIntegralBorel L D
local instance choCoframeCylinderCoordMeas : MeasurableSpace V := borel V
local instance choCoframeCylinderCoordBorel : BorelSpace V := ⟨rfl⟩

private theorem gramReduction_nested (j l : ℕ) (h : j ≤ l) (x y : X)
    (he : gramReduction L D l x = gramReduction L D l y) :
    gramReduction L D j x = gramReduction L D j y := by
  let reduce := DyadicBase.densityQuotientReductionLE D (j + 1) (l + 1) (Nat.succ_le_succ h)
  exact congrArg (fun z : C →ₐ[A] R (l + 1) => reduce.comp z) he

/-- A chart whose reductions factor through finite coordinate reductions is measurable
for the whole-Cho Borel space. -/
theorem gramCylinderChart_measurable
    (param : V → X)
    (factor : ∀ j : ℕ, ∃ a : ℕ, ∃ map : (Fin d → R a) → (C →ₐ[A] R (j + 1)),
      ∀ v : V, gramReduction L D j (param v) = map (fun t => cylinderCoordinateReduction K a (v t))) :
    Measurable param := by
  classical
  letI : ∀ j, Finite (C →ₐ[A] R (j + 1)) := fun j => L.density_Point_finite D (j + 1)
  obtain ⟨_, hBorel, _⟩ :=
    reductionCylinders_borel (gramReduction L D) (gramReduction_nested K L)
  change @Measurable V X _ (@borel X
    (reductionUniformSpace (gramReduction L D)).toTopologicalSpace) param
  rw [hBorel]
  apply measurable_generateFrom
  rintro _ ⟨⟨j, p⟩, rfl⟩
  obtain ⟨a, map, hmap⟩ := factor j
  letI : Finite (R a) := FiniteExtension.congruence_finite K a
  have hpre : param ⁻¹' {x : X | gramReduction L D j x = p} =
      ⋃ z : {w : Fin d → R a // map w = p},
        {v : V | (fun t => cylinderCoordinateReduction K a (v t)) = z.val} := by
    ext v
    simp only [mem_preimage, mem_setOf_eq, mem_iUnion, hmap v]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨z, hz⟩ => hz.symm ▸ z.property⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun z =>
    (coordinateQuotient_fibre_isClopen ((DyadicBase.uniformizer D) ^ a) z.val).isClosed.measurableSet

/-- The centered integral étale chart on a given nonempty Cho reduction fibre
is measurable. Its reductions are those of the same algebraic chart. -/
theorem gramCylinderChart_exists
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (k : ℕ) (p : C →ₐ[A] R (k + 1))
    (x₀ : {x : X // gramReduction L D k x = p}) :
    ∃ chart : V ≃ {x : X // gramReduction L D k x = p}, chart 0 = x₀ ∧
      Measurable (fun z => (chart z).val) := by
  let I := ULift.{u} (Fin d)
  let lift (T : Type u) : (Fin d → T) ≃ (I → T) :=
    Equiv.arrowCongr (Equiv.ulift : I ≃ Fin d).symm (Equiv.refl T)
  obtain ⟨N, E, hZero, hIntegral, _⟩ :=
    L.density_CylinderFiniteParameters D m hm (k + 1) (Nat.succ_pos k) p x₀
  let chart : V ≃ {x : X // gramReduction L D k x = p} := (lift A).trans N
  refine ⟨chart, hZero, gramCylinderChart_measurable K L _ ?_⟩
  intro j
  let r := (k + 1) + (j + 1)
  have hle : j + 1 ≤ r := Nat.le_add_left _ _
  let reduce := DyadicBase.densityQuotientReductionLE D (j + 1) r hle
  refine ⟨j + 1, fun z => reduce.comp (E (j + 1) (lift _ z)).val, ?_⟩
  intro v
  let coords := lift (R (j + 1)) (fun t => cylinderCoordinateReduction K (j + 1) (v t))
  have hEval : (E (j + 1) coords).val =
      (Ideal.Quotient.mkₐ A (Ideal.span {(DyadicBase.uniformizer D) ^ r})).comp (chart v).val :=
    hIntegral (j + 1) (lift A v)
  change gramReduction L D j (chart v).val = reduce.comp (E (j + 1) coords).val
  rw [hEval] <;> exact AlgHom.ext fun _ => rfl

end LocalDensityMass.Manuscript.Section08
