import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentFunctoriality
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-! Compatibility of Cho translations with the terminal-stage successor. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "B" => fun m => GroupAlgebra.carrier (geometricDilatationStage L D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "bound" => L.geometricDilatationStage_identityDefect D 0

/-- The whole inverse Cho coordinate maps commute with the literal stage successor. -/
theorem density_Stage_inverseCoordinates_succ (m : ℕ)
    (hm : bound ≤ m) (hs : bound ≤ m + 1) :
    (L.wholeRhoSourceAlgEquiv D (m + 1) hs).symm.toAlgHom.comp
        (L.geometricDilatationStage_successorMap D m) =
      (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom := by
  letI := L.wholeRhoFibre_smooth D
  have hInj : Function.Injective
      (fun f : B m →ₐ[A] C => f.comp (L.geometricDilatationSourceCoordinateMap D m)) := by
    intro f g h
    apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m C).injective
    simp only [L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m]
    exact congrArg (NaiveOrthogonal.represented L.gram) h
  have hStep : (L.geometricDilatationStage_successorMap D m).comp
        (L.geometricDilatationSourceCoordinateMap D m) =
      L.geometricDilatationSourceCoordinateMap D (m + 1) := by
    exact AlgHom.ext fun _ => rfl
  apply hInj
  change ((L.wholeRhoSourceAlgEquiv D (m + 1) hs).symm.toAlgHom.comp
        (L.geometricDilatationStage_successorMap D m)).comp
          (L.geometricDilatationSourceCoordinateMap D m) =
    (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom.comp
      (L.geometricDilatationSourceCoordinateMap D m)
  rw [AlgHom.comp_assoc, hStep, L.wholeRhoSourceAlgEquiv_inverse,
    L.wholeRhoSourceAlgEquiv_inverse,
    L.wholeRhoToSourceCoordinateMap_comparison,
    L.wholeRhoToSourceCoordinateMap_comparison]

/-- The equivalence from stage group points to Cho points. -/
def densityFromStagePointEquiv (m : ℕ) (hm : bound ≤ m)
    (T : Type u) [CommRing T] [Algebra A T] :
    (affine (A := A) T ⟶ affine (A := A) (B m)) ≃ (C →ₐ[A] T) :=
  (coordinatesEquiv (B m)).trans (L.densityStagePointEquiv D m hm T).symm

/-- For every receiver, the successor maps the image of a Cho point
to the image of that same point in the preceding terminal stage. -/
theorem density_StagePoint_succ (m : ℕ) (hm : bound ≤ m) (hs : bound ≤ m + 1)
    (T : Type u) [CommRing T] [Algebra A T] (p : C →ₐ[A] T) :
    (L.densityFromStagePointEquiv D (m + 1) hs T).symm p ≫
      L.successorComparison D m =
      (L.densityFromStagePointEquiv D m hm T).symm p := by
  apply (coordinatesEquiv (B m)).injective
  change coordinates (B m) (affineMap (L.densityStagePointEquiv D (m + 1) hs T p) ≫
      affineMap (L.geometricDilatationStage_successorMap D m)) =
    coordinates (B m) (affineMap (L.densityStagePointEquiv D m hm T p))
  rw [coordinates_comp, coordinates_affineMap, coordinates_affineMap]
  change (p.comp (L.wholeRhoSourceAlgEquiv D (m + 1) hs).symm.toAlgHom).comp
      (L.geometricDilatationStage_successorMap D m) =
    p.comp (L.wholeRhoSourceAlgEquiv D m hm).symm.toAlgHom
  rw [AlgHom.comp_assoc, L.density_Stage_inverseCoordinates_succ D m hm hs]

/-- Left multiplication by the image of the given Cho point, transported back
through the equivalence on this same receiver. -/
def densityStageLeftEquiv (m : ℕ) (hm : bound ≤ m)
    (T : Type u) [CommRing T] [Algebra A T] (g : C →ₐ[A] T) : (C →ₐ[A] T) ≃ (C →ₐ[A] T) :=
  letI : GrpObj (affine (A := A) (B m)) := (L.geometricDilatationStage D m).group
  let e := L.densityFromStagePointEquiv D m hm T
  e.symm.trans ((Equiv.mulLeft (e.symm g)).trans e)

/-- The successor group homomorphism identifies both left translations. -/
theorem densityStageLeftEquiv_succ (m : ℕ) (hm : bound ≤ m) (hs : bound ≤ m + 1)
    (T : Type u) [CommRing T] [Algebra A T] (g : C →ₐ[A] T) :
    L.densityStageLeftEquiv D m hm T g =
      L.densityStageLeftEquiv D (m + 1) hs T g := by
  let : GrpObj (affine (A := A) (B m)) := (L.geometricDilatationStage D m).group
  let : GrpObj (affine (A := A) (B (m + 1))) := (L.geometricDilatationStage D (m + 1)).group
  let : IsMonHom (L.successorComparison D m) := L.successorComparison_isMonHom D m
  let e := L.densityFromStagePointEquiv D m hm T
  let e' := L.densityFromStagePointEquiv D (m + 1) hs T
  let step := L.successorComparison D m
  have hPoint (p : C →ₐ[A] T) : e'.symm p ≫ step = e.symm p :=
    L.density_StagePoint_succ D m hm hs T p
  apply Equiv.ext
  intro x
  apply e.symm.injective
  change e.symm (e (e.symm g * e.symm x)) = e.symm (e' (e'.symm g * e'.symm x))
  rw [Equiv.symm_apply_apply, ← hPoint (e' (e'.symm g * e'.symm x)), Equiv.symm_apply_apply,
    MonObj.mul_comp, hPoint, hPoint]

/-- The transported translation and its inverse are independent of the terminal
bound, over every receiving algebra. -/
theorem densityStageLeftEquiv_eq (m l : ℕ) (hm : bound ≤ m) (hl : bound ≤ l)
    (T : Type u) [CommRing T] [Algebra A T] (g : C →ₐ[A] T) :
    L.densityStageLeftEquiv D m hm T g =
      L.densityStageLeftEquiv D l hl T g := by
  have compare (i j : ℕ) (hi : bound ≤ i) (hij : i ≤ j) :
      L.densityStageLeftEquiv D i hi T g =
        L.densityStageLeftEquiv D j (hi.trans hij) T g := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact ih.trans (L.densityStageLeftEquiv_succ D j
        (hi.trans hij) (hi.trans (hij.trans (Nat.le_succ j))) T g)
  rcases le_total m l with h | h
  · exact compare m l hm h
  · exact (compare l m hl h).symm

/-- Translating samples from the same integral Cho point gives identical
sections and normalized sums at both terminal bounds. -/
theorem densityStageTranslatedSamples_eq (m l : ℕ) (hm : bound ≤ m) (hl : bound ≤ l)
    (g : C →ₐ[A] A) (k : ℕ) :
    let R := CongruenceRing D.uniformizer (k + 1)
    let red := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ (k + 1)})
    let Q := C →ₐ[A] R
    letI : Finite Q := L.density_Point_finite D (k + 1)
    letI : Fintype Q := Fintype.ofFinite _
    let w := (Nat.card κ : ℝ) ^ ((k + 1) * (n * (n - 1) / 2))
    ∀ a : Q → (C →ₐ[A] A),
      let sample (k : ℕ) (hk : bound ≤ k) (p : Q) :=
        L.densityStageLeftEquiv D k hk A g
          (a ((L.densityStageLeftEquiv D k hk R (red.comp g)).symm p))
      sample m hm = sample l hl ∧
        ∀ f : (C →ₐ[A] A) → ℝ,
          (∑ p : Q, f (sample m hm p)) / w = (∑ p : Q, f (sample l hl p)) / w := by
  intro R red Q w a sample
  have hSample : sample m hm = sample l hl := by
    funext p
    change L.densityStageLeftEquiv D m hm A g
        (a ((L.densityStageLeftEquiv D m hm R (red.comp g)).symm p)) =
      L.densityStageLeftEquiv D l hl A g
        (a ((L.densityStageLeftEquiv D l hl R (red.comp g)).symm p))
    rw [L.densityStageLeftEquiv_eq D m l hm hl A g,
      L.densityStageLeftEquiv_eq D m l hm hl R (red.comp g)]
  exact ⟨hSample, fun f => by rw [hSample]⟩

end LocalDensityMass.BasedLattice
