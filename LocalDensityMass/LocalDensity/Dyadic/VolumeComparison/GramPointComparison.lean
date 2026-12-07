import LocalDensityMass.Invariants.StageCylinderTransport
import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport

/-! The comparison of integral points for `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

universe u

variable {A F : Type u} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n)

private abbrev gramZeroFibre : Type u :=
  {g : Matrix (Fin n) (Fin n) A // g.transpose * L.gram * g = L.gram}

local notation "G" => gramZeroFibre L

private theorem gramIsometry_det_isUnit (g : G) : IsUnit g.val.det := by
  have h := congrArg Matrix.det g.property
  simp only [Matrix.det_mul, Matrix.det_transpose] at h
  have hsq : g.val.det * g.val.det = 1 := by
    apply mul_left_cancel₀ L.gram_det_ne_zero
    calc
      L.gram.det * (g.val.det * g.val.det) = g.val.det * L.gram.det * g.val.det := by ac_rfl
      _ = L.gram.det := h
      _ = L.gram.det * 1 := (mul_one _).symm
  exact IsUnit.of_mul_eq_one _ hsq

/-- In the literal Gram zero fibre, the displayed matrix uniquely determines its
integral inverse. -/
def relativeGramNaivePointEquiv : G ≃ NaiveOrthogonal.Point L.gram A where
  toFun g :=
    { matrix := g.val
      inverse := g.val⁻¹
      mul_inverse := Matrix.mul_nonsing_inv _ (gramIsometry_det_isUnit L g)
      inverse_mul := Matrix.nonsing_inv_mul _ (gramIsometry_det_isUnit L g)
      gram_eq := by simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using g.property }
  invFun p := ⟨p.matrix, by
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using p.gram_eq⟩
  left_inv g := Subtype.ext rfl
  right_inv p := by
    apply NaiveOrthogonal.Point.ext L.gram
    · rfl
    · let g : G := ⟨p.matrix, by
        simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using p.gram_eq⟩
      change p.matrix⁻¹ = p.inverse
      calc
        _ = p.matrix⁻¹ * (p.matrix * p.inverse) := by rw [p.mul_inverse, mul_one]
        _ = (p.matrix⁻¹ * p.matrix) * p.inverse := (mul_assoc _ _ _).symm
        _ = _ := by rw [Matrix.nonsing_inv_mul _ (gramIsometry_det_isUnit L g), one_mul]

variable {κ : Type u} [IsDiscreteValuationRing A] [CharZero A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "C" => L.wholeRhoFibreRing D
local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "X" => (C →ₐ[A] A)

/-- The whole Cho integral points give the Gram zero fibre via the
terminal-stage comparison of the coordinate rings. -/
def choRelativeGramPointEquiv : X ≃ G := by
  let stage : X ≃ (B →ₐ[A] A) := L.densityStagePointEquiv D m hm A
  let naive : (B →ₐ[A] A) ≃ NaiveOrthogonal.Point L.gram A :=
    L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m A
  let gram : NaiveOrthogonal.Point L.gram A ≃ G := (relativeGramNaivePointEquiv L).symm
  exact stage.trans (naive.trans gram)

private abbrev gramForwardEntry (i j : Fin n) : NaiveOrthogonal.Ring L.gram :=
  Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))

/-- The forward matrix entry in the whole Cho coordinate ring. -/
def choRelativeGramEntry (i j : Fin n) : C :=
  let stageMap : B →ₐ[A] C := L.wholeRhoToSourceCoordinateMap D m
  let naiveMap : NaiveOrthogonal.Ring L.gram →ₐ[A] B :=
    L.geometricDilatationSourceCoordinateMap D m
  (stageMap.comp naiveMap) (gramForwardEntry L i j)

/-- The matrix comparison evaluates the retained forward matrix coordinate. -/
theorem choRelativeGramPointEquiv_entry (x : X) (i j : Fin n) :
    (choRelativeGramPointEquiv L D m hm x).val i j = x (choRelativeGramEntry L D m i j) := by
  let stage : B →ₐ[A] A := L.densityStagePointEquiv D m hm A x
  change (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m A stage).matrix i j = _
  calc
    _ = (NaiveOrthogonal.represented L.gram
        (stage.comp (L.geometricDilatationSourceCoordinateMap D m))).matrix i j :=
      congrArg (fun p : NaiveOrthogonal.Point L.gram A => p.matrix i j)
        (L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m A stage)
    _ = _ := rfl

end LocalDensityMass.Manuscript.Section08
