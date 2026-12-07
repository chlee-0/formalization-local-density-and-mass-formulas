import LocalDensityMass.Invariants.FiniteExtensionCoordinateHaar
import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Pi

/-! Coordinate congruence and spectral-norm uniformities agree. -/

noncomputable section

open Function Set Topology

namespace LocalDensityMass.Manuscript.Section07

/-- Open fibres of a family that separates points recover the uniformity on a compact uniform space. -/
theorem reductionUniformSpace_eq_of_compact {X I : Type*} {R : I → Type*}
    [u : UniformSpace X] [CompactSpace X] (red : ∀ i, X → R i)
    (hopen : ∀ i a, IsOpen {x | red i x = a})
    (hsep : ∀ x y, (∀ i, red i x = red i y) → x = y) :
    reductionUniformSpace red = u := by
  let : ∀ i, UniformSpace (R i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (R i) := fun i => discreteTopology_bot (R i)
  let f (x : X) (i : I) : R i := red i x
  have hcont : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_def.2
    intro s _
    have preimage : red i ⁻¹' s = ⋃ b : s, {x | red i x = b.val} := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hx => ⟨⟨red i x, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.property⟩
    rw [preimage]
    exact isOpen_iUnion fun b => hopen i b.val
  have hinj : Injective f := fun _ _ h => hsep _ _ (congrFun h)
  have hcomap : (Pi.uniformSpace R).comap f = reductionUniformSpace red := by
    rw [Pi.uniformSpace_eq, UniformSpace.comap_iInf, reductionUniformSpace]
    congr 1
    funext i
    rw [← UniformSpace.comap_comap]
    rfl
  have ht : (reductionUniformSpace red).toTopologicalSpace = u.toTopologicalSpace := by
    rw [← hcomap, UniformSpace.toTopologicalSpace_comap]
    exact (hcont.isClosedEmbedding hinj).isEmbedding.isInducing.eq_induced.symm
  exact unique_uniformity_of_compact ht rfl

/-- Restricting the family of reductions to a subtype induces the same
uniformity as the subtype of the congruence space. -/
theorem reductionUniformSpace_subtype {X I : Type*} {R : I → Type*}
    (red : ∀ i, X → R i) (s : Set X) :
    reductionUniformSpace (fun i (x : s) => red i x.val) =
      (reductionUniformSpace red).comap Subtype.val := by
  simp only [reductionUniformSpace, UniformSpace.comap_iInf, ← UniformSpace.comap_comap]
  rfl

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe uF

local instance coordinateCongruence_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uF) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance coordinateCongruence_charZero : CharZero F := charZero F
local instance coordinateCongruence_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance coordinateCongruence_ultrametric : IsUltrametricDist F := ultrametric F
local instance coordinateCongruence_proper : ProperSpace F := proper F
local instance coordinateCongruence_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance coordinateCongruence_residueFintype : Fintype (Residue F) := residueFintype F
local instance coordinateCongruence_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance coordinateCongruence_compactIntegers : CompactSpace (Integers F) := NormedDyadicField.integer_compact F

/-- The coordinate reductions at all positive depths induce the
spectral-norm product uniformity and its restriction to every subtype. -/
theorem finiteExtension_coordinateCongruence_uniformity (d : ℕ) :
    let D := base F
    let V := Fin d → Integers F
    let red (r : {r : ℕ // 0 < r}) (x : V) : Fin d → CongruenceRing D.uniformizer r.val :=
      fun i => Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r.val}) (x i)
    reductionUniformSpace red = (inferInstance : UniformSpace V) ∧
    ∀ s : Set V, reductionUniformSpace (fun r (x : s) => red r x.val) =
      (inferInstance : UniformSpace s) := by
  intro D V red
  have hall : reductionUniformSpace red = (inferInstance : UniformSpace V) := by
    apply reductionUniformSpace_eq_of_compact
    · intro r a
      let : Finite (CongruenceRing D.uniformizer r.val) := D.quotient_finite r.val
      exact (coordinateQuotient_fibre_isClopen (D.uniformizer ^ r.val) a).isOpen
    · intro x y h
      funext i
      let I : Ideal (Integers F) := Ideal.span {D.uniformizer}
      have hI : I ≠ ⊤ := fun hi =>
        D.uniformizer_irreducible.not_isUnit (Ideal.span_singleton_eq_top.mp hi)
      have hmem : x i - y i ∈ ⨅ r : ℕ, I ^ r := by
        apply Ideal.mem_iInf.mpr
        intro r
        cases r with
        | zero => simp
        | succ r =>
          rw [show I ^ (r + 1) = Ideal.span {D.uniformizer ^ (r + 1)} from
            Ideal.span_singleton_pow D.uniformizer (r + 1)]
          exact Ideal.Quotient.eq.mp (congrFun (h ⟨r + 1, Nat.succ_pos r⟩) i)
      rw [I.iInf_pow_eq_bot_of_isLocalRing hI, Ideal.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
  refine ⟨hall, fun s => ?_⟩
  rw [reductionUniformSpace_subtype, hall]
  rfl

end LocalDensityMass.FiniteExtension
