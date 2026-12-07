import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitNorm
import LocalDensityMass.Geometry.Residual.ReducedResidualQuadraticTargetBasic

/-! Unit-norm symmetry on the reduced universal parameter fibre.
All tensor and target nilradical quotients are the ones. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- The entire parameter algebra maps by the true tensor inclusion and nilradical quotient. -/
def reflectionReducedParameterMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    R →ₐ[A] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  exact ((Ideal.Quotient.mkₐ κ (nilradical B)).restrictScalars A).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[A] B)

/-- Every localized parameter retains its full tensor-quotient value. -/
theorem reflectionReducedParameterMap_apply :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    ∀ r : R, L.reflectionReducedParameterMap D i r =
      Ideal.Quotient.mk (nilradical B) ((1 : κ) ⊗ₜ[A] r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  intro r
  rfl

/-- The whole unit symmetry on same reduced universal parameter fibre. -/
def reflectionUniversalUnitPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  exact L.reflectionUnitPoint D i
    ((pUniversal).map (L.reflectionReducedParameterMap D i))

/-- Both universal matrix arrays give coordinates in same full target. -/
def reflectionUniversalUnitCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    L.residualQuadraticRing D i →ₐ[κ] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).symm (L.reflectionUniversalUnitPoint D i)

/-- All full quadratic equations descend through the entire target nilradical. -/
def reflectionUniversalReducedUnitCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    L.residualReducedQuadraticRing D i →ₐ[κ] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI : IsReduced Bred :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact L.residualReducedQuadraticPointCoordinates D i Bred
    (L.reflectionUniversalUnitPoint D i)

/-- The target quotient recovers the entire full symmetry map. -/
theorem reflectionUniversalReducedUnitCoordinates_full :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    (L.reflectionUniversalReducedUnitCoordinates D i).comp
      (L.residualReducedQuadraticQuotient D i) = L.reflectionUniversalUnitCoordinates D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI : IsReduced Bred :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact L.residualReducedQuadraticPointCoordinates_comp D i Bred
    (L.reflectionUniversalUnitPoint D i)

/-- The affine coordinate morphism with its target named before specialization. -/
def reflectionReducedCoordinatesMorphism
    {T : Type u} [CommRing T] [Algebra κ T]
    (f : L.residualReducedQuadraticRing D i →ₐ[κ] T) :
    AffineEtaleReduction.affine (A := κ) T ⟶
      Over.mk (L.residualReducedQuadraticProjection D i) :=
  AffineEtaleReduction.affineMap f

/-- The complete underlying scheme map remains the Spec.map of the same coordinates. -/
theorem reflectionReducedCoordinates_morphism_left
    {T : Type u} [CommRing T] [Algebra κ T]
    (f : L.residualReducedQuadraticRing D i →ₐ[κ] T) :
    (L.reflectionReducedCoordinatesMorphism D i f).left =
      Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

/-- Affine morphism into same reduced quadratic target. -/
def reflectionUniversalUnitMorphism :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    AffineEtaleReduction.affine (A := κ) Bred ⟶
      Over.mk (L.residualReducedQuadraticProjection D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  exact L.reflectionReducedCoordinatesMorphism D i
    (L.reflectionUniversalReducedUnitCoordinates D i)

/-- Thin comparison for the named inclusion, before any universal tensor coordinates are expanded. -/
theorem reflectionReducedCoordinates_affineTriangle
    {T : Type u} [CommRing T] [Algebra κ T]
    (f : L.residualReducedQuadraticRing D i →ₐ[κ] T) :
    L.reflectionReducedCoordinatesMorphism D i f ≫
      L.residualReducedQuadraticInclusionOver D i =
      AffineEtaleReduction.affineMap (f.comp (L.residualReducedQuadraticQuotient D i)) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, L.reflectionReducedCoordinates_morphism_left D i]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (L.residualReducedQuadraticQuotient D i).toRingHom) =
    Spec.map (CommRingCat.ofHom (f.comp (L.residualReducedQuadraticQuotient D i)).toRingHom)
  rw [← Spec.map_comp]
  rfl

/-- The whole named-target triangle is transported before specializing either coordinate map. -/
theorem reflectionReducedCoordinates_fullTriangle
    {T : Type u} [CommRing T] [Algebra κ T]
    (f : L.residualReducedQuadraticRing D i →ₐ[κ] T)
    (g : L.residualQuadraticRing D i →ₐ[κ] T)
    (h : f.comp (L.residualReducedQuadraticQuotient D i) = g) :
    L.reflectionReducedCoordinatesMorphism D i f ≫
      L.residualReducedQuadraticInclusionOver D i = AffineEtaleReduction.affineMap g := by
  exact (L.reflectionReducedCoordinates_affineTriangle D i f).trans
    (congrArg (fun q : L.residualQuadraticRing D i →ₐ[κ] T =>
      AffineEtaleReduction.affineMap q) h)

end LocalDensityMass.BasedLattice
