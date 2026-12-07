import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Transport of Cho cylinders and weighted tests to a terminal stage. -/

noncomputable section

open scoped BigOperators

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Point transport uses the inverse of the whole-algebra equivalence. -/
def densityStagePointEquiv (T : Type u) [CommRing T] [Algebra A T] :
    (L.wholeRhoFibreRing D →ₐ[A] T) ≃
      ((L.geometricDilatationStage D m).carrier →ₐ[A] T) :=
  (L.wholeRhoSourceAlgEquiv D m hm).arrowCongr (AlgEquiv.refl : T ≃ₐ[A] T)

/-- The same transport commutes with all receiving-algebra maps. -/
theorem density_StagePointEquiv_comp {T U : Type u}
    [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]
    (s : T →ₐ[A] U) (x : L.wholeRhoFibreRing D →ₐ[A] T) :
    L.densityStagePointEquiv D m hm U (s.comp x) =
      s.comp (L.densityStagePointEquiv D m hm T x) := by
  change (s.comp x).comp (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom =
    s.comp (x.comp (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom)
  exact AlgHom.comp_assoc _ _ _

/-- The entire integral cylinder over a Cho point is the stage cylinder over
its transported point on the branch determined by its first reduction. -/
theorem density_StageCylinderEquiv (r : ℕ) (hr : 0 < r)
    (w : L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) :
    let B := (L.geometricDilatationStage D m).carrier
    let R := CongruenceRing D.uniformizer
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let t := L.densityStagePointEquiv D m hm (R r) w
    let z := (D.densityQuotientReductionLE 1 r hr).comp t
    let P := {x : B →ₐ[A] A // (red 1).comp x = z}
    ∃ e : {x : L.wholeRhoFibreRing D →ₐ[A] A // (red r).comp x = w} ≃
        {y : P // (red r).comp y.val = t},
      ∀ x, (e x).val.val = L.densityStagePointEquiv D m hm A x.val := by
  intro B R red t z P
  let e := L.densityStagePointEquiv D m hm A
  let er := L.densityStagePointEquiv D m hm (R r)
  have hCong (x : L.wholeRhoFibreRing D →ₐ[A] A) :
      (red r).comp x = w ↔ (red r).comp (e x) = t := by
    change (red r).comp x = w ↔ (red r).comp (e x) = er w
    rw [← L.density_StagePointEquiv_comp D m hm (red r) x]
    exact er.injective.eq_iff.symm
  have hred : (D.densityQuotientReductionLE 1 r hr).comp (red r) = red 1 :=
    AlgHom.ext fun _ => rfl
  have hFirst {x : B →ₐ[A] A} (hx : (red r).comp x = t) : (red 1).comp x = z := by
    rw [← hred, AlgHom.comp_assoc, hx]
  let restrict := e.subtypeEquiv (q := fun x => (red r).comp x = t) hCong
  let addBranch := (Equiv.subtypeSubtypeEquivSubtype
    (p := fun x : B →ₐ[A] A => (red 1).comp x = z)
    (q := fun x => (red r).comp x = t) (fun {_} => hFirst)).symm
  exact ⟨restrict.trans addBranch, fun _ => rfl⟩

/-- Transport preserves the weighted whole-model sum with the test reindexed
by the inverse of the point map. -/
theorem density_StageCylinder_sum {W : Type*} [Field W]
    (r : ℕ) (test : (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) → W) :
    let P := L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r
    let Q := (L.geometricDilatationStage D m).carrier →ₐ[A] CongruenceRing D.uniformizer r
    let e := L.densityStagePointEquiv D m hm (CongruenceRing D.uniformizer r)
    letI : Finite P := L.density_Point_finite D r
    letI : Finite Q := L.density_stagePoint_finite D m hm r
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype Q := Fintype.ofFinite _
    let weight := (Nat.card κ : W) ^ (r * (n * (n - 1) / 2))
    (∑ p : P, test p) / weight = (∑ q : Q, test (e.symm q)) / weight := by
  intro P Q e
  let : Finite P := L.density_Point_finite D r
  let : Finite Q := L.density_stagePoint_finite D m hm r
  let : Fintype P := Fintype.ofFinite _
  let : Fintype Q := Fintype.ofFinite _
  exact congrArg (fun s => s / (Nat.card κ : W) ^ (r * (n * (n - 1) / 2)))
    (e.symm.sum_comp test).symm

end LocalDensityMass.BasedLattice
