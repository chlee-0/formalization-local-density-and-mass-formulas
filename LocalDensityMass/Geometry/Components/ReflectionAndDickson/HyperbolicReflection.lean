import LocalDensityMass.Lattice.HyperbolicModelExtension
import LocalDensityMass.Lattice.HyperbolicOnePlaneSplitting
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration

/-! The integral reflection extends by the identity on the added plane. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Matrix
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s i : ℕ)

local notation "t" => (fun _ : Fin 1 => s)
local notation "M" => multiHyperbolicSum D L t
local notation "S₁" => hyperbolicOnePlaneSplitting D L s
local notation "hπ" => D.uniformizer_irreducible.ne_zero
variable (v : L.normLattice D.uniformizer i) (hv : IsUnit (L.integralQValue D.uniformizer i v))

set_option maxRecDepth 1024
set_option maxHeartbeats 800000

/-- A norm-lattice vector belongs to the same norm lattice of the sum. -/
def hyperbolicReflectionVector : (M).normLattice D.uniformizer i :=
  ⟨(S₁).coordinates ((v : Fin n → A), 0),
    ((S₁).normLattice_mem i _).mpr ⟨v.property, dvd_zero _, dvd_zero _⟩⟩

local notation "vₘ" => L.hyperbolicReflectionVector D s i v

private theorem hyperbolicReflection_pairing (x : Fin n → A) (y : Fin 2 → A) :
    (M).h vₘ ((S₁).coordinates (x, y)) = L.h v x := by
  change (M).h ((S₁).coordinates ((v : Fin n → A), 0)) ((S₁).coordinates (x, y)) = L.h v x
  rw [(S₁).pairing]
  simp

/-- The normalized integral value is unchanged by the inclusion. -/
theorem hyperbolicReflection_norm :
    (M).integralQValue D.uniformizer i vₘ = L.integralQValue D.uniformizer i v := by
  have htwo : (2 : A) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  apply mul_left_cancel₀ (mul_ne_zero htwo (pow_ne_zero i hπ))
  rw [(M).integralQValue_spec, L.integralQValue_spec]
  exact L.hyperbolicReflection_pairing D s i v v 0

include hv in
/-- The embedded vector retains its unit normalized norm. -/
theorem hyperbolicReflection_unit : IsUnit ((M).integralQValue D.uniformizer i vₘ) :=
  (L.hyperbolicReflection_norm D s i v).symm ▸ hv

local notation "hvₘ" => L.hyperbolicReflection_unit D s i v hv

private theorem hyperbolicReflection_coefficient (x : Fin n → A) (y : Fin 2 → A) :
    (M).reflectionCoefficient D.uniformizer i hπ vₘ hvₘ ((S₁).coordinates (x, y)) =
      L.reflectionCoefficient D.uniformizer i hπ v hv x := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hπ) hv.ne_zero)
  let c := (M).reflectionCoefficient D.uniformizer i hπ vₘ hvₘ ((S₁).coordinates (x, y))
  calc
    _ = D.uniformizer^i * (M).integralQValue D.uniformizer i vₘ * c :=
      congrArg (fun q : A => D.uniformizer^i * q * c) (L.hyperbolicReflection_norm D s i v).symm
    _ = (M).h vₘ ((S₁).coordinates (x, y)) := (M).reflectionCoefficient_spec D.uniformizer i hπ vₘ hvₘ _
    _ = L.h v x := L.hyperbolicReflection_pairing D s i v x y
    _ = _ := (L.reflectionCoefficient_spec D.uniformizer i hπ v hv x).symm

/-- The reflection on the direct sum applies the old reflection and fixes the plane. -/
theorem hyperbolicReflection_linear (x : Fin n → A) (y : Fin 2 → A) :
    (M).reflectionLinear D.uniformizer i hπ vₘ hvₘ ((S₁).coordinates (x, y)) =
      (S₁).coordinates (L.reflectionLinear D.uniformizer i hπ v hv x, y) := by
  rw [(M).reflectionLinear_apply, L.reflectionLinear_apply,
    L.hyperbolicReflection_coefficient D s i v hv]
  let c := L.reflectionCoefficient D.uniformizer i hπ v hv x
  change (S₁).coordinates (x, y) - c • (S₁).coordinates ((v : Fin n → A), 0) =
    (S₁).coordinates (x - c • (v : Fin n → A), y)
  have h : (x, y) - c • ((v : Fin n → A), (0 : Fin 2 → A)) =
      (x - c • (v : Fin n → A), y) := by
    apply Prod.ext
    · rfl
    · change y - c • (0 : Fin 2 → A) = y
      simp
  calc
    _ = (S₁).coordinates (x, y) - (S₁).coordinates (c • ((v : Fin n → A), (0 : Fin 2 → A))) :=
      congrArg (fun z => (S₁).coordinates (x, y) - z)
        (map_smul (S₁).coordinates c ((v : Fin n → A), (0 : Fin 2 → A))).symm
    _ = (S₁).coordinates ((x, y) - c • ((v : Fin n → A), (0 : Fin 2 → A))) :=
      (map_sub (S₁).coordinates (x, y) (c • ((v : Fin n → A), (0 : Fin 2 → A)))).symm
    _ = _ := congrArg (fun z => (S₁).coordinates z) h

local notation "rₗ" => L.integralReflectionNaivePoint D.uniformizer i hπ v hv
local notation "rₘ" => integralReflectionNaivePoint (n := n + 2 * 1) M D.uniformizer i hπ vₘ hvₘ

/-- The whole naive point of the target reflection is the identity extension. -/
theorem hyperbolicReflection_naivePoint :
    L.hyperbolicNaivePoint D t rₗ = rₘ := by
  apply NaiveOrthogonal.Point.matrix_injective (M).gram
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := (S₁).coordinates.surjective z
  change (L.hyperbolicNaivePoint D t rₗ).matrix *ᵥ (S₁).coordinates (x, y) =
    (rₘ).matrix *ᵥ (S₁).coordinates (x, y)
  rw [L.hyperbolicNaivePoint_matrix]
  change (hyperbolicMatrixExtension (k := 1) (rₗ).matrix) *ᵥ
    twistCoordinates (x, fun _ : Fin 1 => y) = (rₘ).matrix *ᵥ (S₁).coordinates (x, y)
  rw [hyperbolicMatrixExtension_coordinates, (M).integralReflectionNaivePoint_apply D.uniformizer i hπ vₘ hvₘ]
  change (S₁).coordinates ((rₗ).matrix *ᵥ x, y) =
    (M).reflectionLinear D.uniformizer i hπ vₘ hvₘ ((S₁).coordinates (x, y))
  exact (congrArg (fun w => (S₁).coordinates (w, y))
    (L.integralReflectionNaivePoint_apply D.uniformizer i hπ v hv x)).trans
      (L.hyperbolicReflection_linear D s i v hv x y).symm

variable [IsAdicComplete (maximalIdeal A) A]

private theorem stageNaivePoint_integralLift (m : ℕ) (g : NaiveOrthogonal.Point L.gram A) :
    L.stageNaivePoint D m (L.integralIsometryPointHom D m g) = g := by
  rw [integralIsometryPointHom_coordinates]
  change NaiveOrthogonal.represented L.gram
    ((coordinates (L.geometricDilatationStage D m).carrier
      (affineMap (L.isometryAlgebraMap D m A g))).comp
      (L.geometricDilatationSourceCoordinateMap D m)) = g
  rw [coordinates_affineMap, isometryAlgebraMap_comparison, NaiveOrthogonal.represented_lift]

/-- The smooth-model extension carries the integral lift of the old reflection
to the integral lift of its extension. -/
theorem hyperbolicReflection_integralLift (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    L.integralIsometryPointHom D mL rₗ ≫ L.hyperbolicModelExtension D t mL mM hmL =
      (M).integralIsometryPointHom D mM rₘ := by
  letI : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject (M).gram
  apply ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM (affine (A := A) A)).injective
  apply (NaiveOrthogonal.affinePointsMulEquiv (M).gram A).injective
  let x := L.integralIsometryPointHom D mL rₗ
  let y := (M).integralIsometryPointHom D mM rₘ
  let e := L.hyperbolicModelExtension D t mL mM hmL
  have h : (M).stageNaivePoint D mM (x ≫ e) = (M).stageNaivePoint D mM y := by
    calc
      _ = L.hyperbolicNaivePoint D t (L.stageNaivePoint D mL x) :=
        L.hyperbolicModelExtension_naivePoint D t mL mM hmL x
      _ = L.hyperbolicNaivePoint D t rₗ :=
        congrArg (L.hyperbolicNaivePoint D t) (L.stageNaivePoint_integralLift D mL rₗ)
      _ = rₘ := L.hyperbolicReflection_naivePoint D s i v hv
      _ = _ := ((M).stageNaivePoint_integralLift D mM rₘ).symm
  exact ((M).stageNaivePoint_eq_affinePoints D mM (x ≫ e)).symm.trans
    (h.trans ((M).stageNaivePoint_eq_affinePoints D mM y))

end LocalDensityMass.BasedLattice
