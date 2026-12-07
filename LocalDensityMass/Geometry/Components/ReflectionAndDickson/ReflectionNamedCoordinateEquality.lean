import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionFullCoordinatePoints
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityCoordinateConversion
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedIdentityCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- Reflection parameters retain finite type through tensor and whole nilradical quotient. -/
theorem reflectionNamedParameter_finiteType :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    Algebra.FiniteType κ Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra.Smooth A R := L.reflectionOpen_smooth _ _ _
  letI : Algebra.FiniteType A R := inferInstance
  letI : Algebra.FiniteType κ B := Algebra.FiniteType.baseChange («R» := A) (A := R) κ
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ (nilradical B))
    Ideal.Quotient.mk_surjective

/-- All closed-field evaluations detect zero in same reduced parameter quotient. -/
theorem reflectionNamedParameter_zero_of_points
    {K : Type u} [Field K] [Algebra κ K] [IsAlgClosed K] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    ∀ r : Bred, (∀ η : Bred →ₐ[κ] K, η r = 0) → r = 0 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Module.Flat κ Bred := L.reflectionReducedParameter_flatBinding D i
  letI : Algebra.FiniteType κ Bred := L.reflectionNamedParameter_finiteType D i
  letI : Algebra.FiniteType K (K ⊗[κ] Bred) :=
    Algebra.FiniteType.baseChange («R» := κ) (A := Bred) K
  letI : IsReduced Bred :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  let j : Bred →ₐ[κ] K ⊗[κ] Bred := Algebra.TensorProduct.includeRight
  intro r hr
  have hn : IsNilpotent (j r) := by
    apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := K)
    intro Φ
    exact hr ((Φ.restrictScalars κ).comp j)
  obtain ⟨e, he⟩ := hn
  have hz : r ^ e = 0 := by
    apply Algebra.TensorProduct.includeRight_injective (algebraMap κ K).injective
    change j (r ^ e) = j 0
    rw [map_pow, he, map_zero]
  exact (show IsNilpotent r from ⟨e, hz⟩).eq_zero

/-- Whole target maps agree when every closed-field evaluation agrees. -/
theorem reflectionNamedParameter_maps_ext
    {K C : Type u} [Field K] [Algebra κ K] [IsAlgClosed K]
    [CommRing C] [Algebra κ C] :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    ∀ f g : C →ₐ[κ] Bred,
      (∀ η : Bred →ₐ[κ] K, η.comp f = η.comp g) → f = g := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  intro f g h
  apply AlgHom.ext
  intro c
  apply sub_eq_zero.mp
  apply L.reflectionNamedParameter_zero_of_points (K := K) D i
  intro η
  rw [map_sub]
  exact sub_eq_zero.mpr (AlgHom.congr_fun (h η) c)


/-- The full coordinate map is the unit map on same reduced parameter fibre. -/
theorem reflectionNamedReducedCoordinates_own (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    L.reflectionReducedFullCoordinates D i m hm i =
      L.reflectionUniversalUnitCoordinates D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  apply L.reflectionNamedParameter_maps_ext (K := AlgebraicClosure κ) D i
  intro η
  have h := L.reflectionFullCoordinateFieldPoints D i η
  dsimp only [reflectionFullCoordinateFieldComparison] at h
  exact (h m hm).1


end LocalDensityMass.BasedLattice
