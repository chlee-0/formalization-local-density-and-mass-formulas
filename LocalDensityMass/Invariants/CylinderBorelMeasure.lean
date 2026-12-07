import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity
import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! The finite Borel measure of a Cho branch is determined by its cylinders. -/

noncomputable section

open scoped Topology Uniformity
open Filter MeasureTheory Set TopologicalSpace

namespace LocalDensityMass.Manuscript.Section07

/-- The fibres of the reductions are a countable topological basis and a
π-system for the topology induced by the nested finite reductions. -/
theorem reductionCylinders_borel {X : Type*} {R : ℕ → Type*} [∀ k, Finite (R k)]
    (red : ∀ k, X → R k)
    (nested : ∀ j r, j ≤ r → ∀ x y, red r x = red r y → red j x = red j y) :
    letI : UniformSpace X := reductionUniformSpace red
    let C : Set (Set X) := range (fun p : Σ k, R k => {x | red p.1 x = p.2})
    IsTopologicalBasis C ∧ borel X = MeasurableSpace.generateFrom C ∧ IsPiSystem C := by
  let : UniformSpace X := reductionUniformSpace red
  intro C
  let K (k : ℕ) : Set (X × X) := {xy | red k xy.1 = red k xy.2}
  have directedK : Directed (· ≥ ·) K := by
    intro j r
    refine ⟨max j r, ?_, ?_⟩
    · intro xy h
      exact nested j _ (le_max_left _ _) xy.1 xy.2 h
    · intro xy h
      exact nested r _ (le_max_right _ _) xy.1 xy.2 h
  have hU : (𝓤 X).HasBasis (fun _ : ℕ => True) K := by
    change (𝓤[reductionUniformSpace red]).HasBasis (fun _ : ℕ => True) K
    simp only [iInf_uniformity, uniformity_comap, bot_uniformity, Filter.comap_principal]
    exact Filter.hasBasis_iInf_principal directedK
  have hN (x : X) : (𝓝 x).HasBasis (fun _ : ℕ => True) (fun k => {y | red k y = red k x}) :=
    nhds_basis_uniformity hU
  have hBasis : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨k, p⟩, rfl⟩
      apply isOpen_iff_mem_nhds.2
      intro x hx
      exact (hN x).mem_iff.2 ⟨k, trivial, fun y hy => hy.trans hx⟩
    · intro x U hx hUopen
      obtain ⟨k, _, hk⟩ := (hN x).mem_iff.1 (hUopen.mem_nhds hx)
      exact ⟨{y | red k y = red k x}, ⟨⟨k, red k x⟩, rfl⟩, rfl, hk⟩
  let : ∀ k, Countable (R k) := fun _ => inferInstance
  let : SecondCountableTopology X := hBasis.secondCountableTopology (countable_range _)
  refine ⟨hBasis, hBasis.borel_eq_generateFrom, ?_⟩
  rintro _ ⟨⟨j, p⟩, rfl⟩ _ ⟨⟨r, q⟩, rfl⟩ ⟨x, hxj, hxr⟩
  rcases le_total j r with hjr | hrj
  · refine ⟨⟨r, q⟩, ?_⟩
    ext y
    change red r y = q ↔ red j y = p ∧ red r y = q
    exact ⟨fun hy => ⟨(nested j r hjr y x (hy.trans hxr.symm)).trans hxj, hy⟩, And.right⟩
  · refine ⟨⟨j, p⟩, ?_⟩
    ext y
    change red j y = p ↔ red j y = p ∧ red r y = q
    exact ⟨fun hy => ⟨hy, (nested r j hrj y x (hy.trans hxj.symm)).trans hxr⟩, And.left⟩

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Finite Borel measures on the Cho branch agree if the masses of
all positive-depth cylinders on that branch agree. The depth-one cylinder
in this branch is the entire space. -/
theorem density_Cylinder_borelMeasure_ext
    (z : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer 1) :
    let B := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let X := {x : B →ₐ[A] A // (red 1).comp x = z}
    let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
    letI : UniformSpace X := reductionUniformSpace rho
    letI : MeasurableSpace X := borel X
    ∀ (μ ν : Measure X) [IsFiniteMeasure μ],
      (∀ (k : ℕ) (p : B →ₐ[A] R (k + 1)),
        (s 1 (k + 1) (Nat.succ_pos k)).comp p = z →
          μ {x | rho k x = p} = ν {x | rho k x = p}) → μ = ν := by
  intro B R s red X rho μ ν hμ hmass
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  let : ∀ k, Finite (B →ₐ[A] R (k + 1)) := fun k => L.density_Point_finite D (k + 1)
  have factor (j r : ℕ) (h : j ≤ r) (x : X) :
      (s (j + 1) (r + 1) (Nat.succ_le_succ h)).comp (rho r x) = rho j x := by
    let t := s (j + 1) (r + 1) (Nat.succ_le_succ h)
    have hred : t.comp (red (r + 1)) = red (j + 1) := AlgHom.ext fun _ => rfl
    change t.comp ((red (r + 1)).comp x.val) = (red (j + 1)).comp x.val
    rw [← AlgHom.comp_assoc, hred]
  have nested (j r : ℕ) (h : j ≤ r) (x y : X) (hxy : rho r x = rho r y) :
      rho j x = rho j y := by
    rw [← factor j r h x, ← factor j r h y, hxy]
  obtain ⟨_, hBorel, hPi⟩ := reductionCylinders_borel rho nested
  apply MeasureTheory.ext_of_generate_finite _ hBorel hPi
  · rintro _ ⟨⟨k, p⟩, rfl⟩
    change μ {x | rho k x = p} = ν {x | rho k x = p}
    by_cases hp : (s 1 (k + 1) (Nat.succ_pos k)).comp p = z
    · exact hmass k p hp
    · have empty : {x | rho k x = p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        change rho k x = p at hx
        apply hp
        rw [← hx]
        exact (factor 0 k (Nat.zero_le k) x).trans x.property
      simp only [empty, measure_empty]
  · have whole : {x | rho 0 x = z} = univ := Set.eq_univ_of_forall fun x => x.property
    have hz : (s 1 1 (Nat.succ_pos 0)).comp z = z := by
      apply AlgHom.ext
      intro b
      change s 1 1 (Nat.succ_pos 0) (z b) = z b
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z b)
      rw [← ha]
      rfl
    simpa only [whole] using hmass 0 z hz

end LocalDensityMass.BasedLattice
