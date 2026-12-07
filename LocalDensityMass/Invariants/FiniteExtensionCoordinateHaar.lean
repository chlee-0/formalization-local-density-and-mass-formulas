import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import LocalDensityMass.Invariants.CoordinateHaarCylinderMass

/-! The coordinate Haar normalization in the spectral-norm topology. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal

namespace LocalDensityMass.Manuscript.Section07

/-- In the product of a compact Hausdorff topological ring, every coordinate
fibre modulo a principal ideal of finite index is clopen. -/
theorem coordinateQuotient_fibre_isClopen {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    (t : A) [Finite (A ⧸ Ideal.span {t})] {d : ℕ}
    (a : Fin d → A ⧸ Ideal.span {t}) :
    IsClopen {x : Fin d → A | (fun i => Ideal.Quotient.mk (Ideal.span {t}) (x i)) = a} := by
  classical
  let I : Ideal A := Ideal.span {t}
  let red (x : Fin d → A) : Fin d → A ⧸ I := fun i => Ideal.Quotient.mk I (x i)
  let fibre (b : Fin d → A ⧸ I) : Set (Fin d → A) := {x | red x = b}
  have hclosed (b : Fin d → A ⧸ I) : IsClosed (fibre b) := by
    choose v hv using fun i => Ideal.Quotient.mk_surjective (b i)
    let g (y : Fin d → A) : Fin d → A := fun i => v i + t * y i
    have hg : Continuous g :=
      continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
    have heq : fibre b = range g := by
      ext x
      constructor
      · intro hx
        have hd (i : Fin d) : t ∣ x i - v i := by
          have h := congrFun (show red x = b from hx) i
          rw [← hv i] at h
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
        choose y hy using hd
        exact ⟨y, funext fun i => ((eq_add_of_sub_eq (hy i)).trans (add_comm _ _)).symm⟩
      · rintro ⟨y, rfl⟩
        change red (g y) = b
        funext i
        rw [← hv i]
        apply Ideal.Quotient.eq.mpr
        change v i + t * y i - v i ∈ Ideal.span {t}
        rw [add_comm, add_sub_cancel_right]
        exact Ideal.mem_span_singleton.mpr ⟨y i, rfl⟩
    rw [heq]
    exact (isCompact_range hg).isClosed
  change IsClopen (fibre a)
  refine ⟨hclosed a, ?_⟩
  apply isClosed_compl_iff.mp
  have hcompl : (fibre a)ᶜ = ⋃ b : {b : Fin d → A ⧸ I // b ≠ a}, fibre b.val := by
    ext x
    change red x ≠ a ↔ x ∈ ⋃ b : {b : Fin d → A ⧸ I // b ≠ a}, fibre b.val
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨⟨red x, h⟩, rfl⟩,
      fun ⟨b, hb⟩ => fun ha => b.property (hb.symm.trans ha)⟩
  rw [hcompl]
  exact isClosed_iUnion_of_finite fun b => hclosed b.val

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe uF

local instance coordinateHaar_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uF) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance coordinateHaar_charZero : CharZero F := charZero F
local instance coordinateHaar_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance coordinateHaar_ultrametric : IsUltrametricDist F := ultrametric F
local instance coordinateHaar_proper : ProperSpace F := proper F
local instance coordinateHaar_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance coordinateHaar_residueFintype : Fintype (Residue F) := residueFintype F
local instance coordinateHaar_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance coordinateHaar_compactIntegers : CompactSpace (Integers F) := NormedDyadicField.integer_compact F

/-- In the finite-extension topology, the normalized additive
coordinate Haar measure gives the depth-`r` congruence fibre
mass `q^(-r*d)`. -/
theorem finiteExtension_coordinateHaar_cylinder_mass (d r : ℕ) :
    let D := base F
    let V := Fin d → Integers F
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ a : Fin d → CongruenceRing D.uniformizer r,
      addHaarMeasure (⊤ : PositiveCompacts V)
        {x : V | (fun i => Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ r}) (x i)) = a} =
          ((Nat.card (Residue F) : ℝ≥0∞) ^ (r * d))⁻¹ := by
  intro D V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro a
  let : Finite (CongruenceRing D.uniformizer r) := D.quotient_finite r
  apply BasedLattice.density_coordinateHaar_cylinder_mass D r _ a
  intro b
  exact (coordinateQuotient_fibre_isClopen (D.uniformizer ^ r) b).isClosed.measurableSet

end LocalDensityMass.FiniteExtension
