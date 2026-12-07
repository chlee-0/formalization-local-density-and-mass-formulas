import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitNaturality
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawParameterIso
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitCoordinateNaturality

/-! Unit reflection on the same raw parameter fibre. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- The unit symmetry uses the raw universal tensor point and inverse norm. -/
def reflectionRawUnitPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact L.reflectionUnitPoint D i
    ((pUniversal).map (Algebra.TensorProduct.includeRight : R →ₐ[A] B))

/-- The entire parameter equation identifies both pulled-back unit arrays with same raw point. -/
theorem reflectionRawUnitPoint_eq (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    QuadraticOrthogonal.pointMap (A := κ) (M := L.Residual D i) (T := Bred) (U := B)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (L.reflectionRawParameterEquiv D i hi).toAlgHom
      (L.reflectionUniversalUnitPoint D i) = L.reflectionRawUnitPoint D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  have hp := L.reflectionTensorPoint_map_comp D i pUniversal
    (L.reflectionReducedParameterMap D i)
    ((L.reflectionRawParameterEquiv D i hi).toAlgHom.restrictScalars A)
  rw [L.reflectionRawParameterEquiv_parameter] at hp
  have h := L.reflectionUnitPoint_receiving_natural D i
    (T := Bred) (U := B) (L.reflectionRawParameterEquiv D i hi).toAlgHom
    ((pUniversal).map (L.reflectionReducedParameterMap D i))
  exact h.trans (congrArg (L.reflectionUnitPoint D (T := B) i) hp)

/-- Both raw arrays give coordinates in same full quadratic target. -/
def reflectionRawUnitCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.residualQuadraticRing D i →ₐ[κ] B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).symm (L.reflectionRawUnitPoint D i)

/-- Whole receiving naturality and the point equality compare entire full coordinates. -/
theorem reflectionRawUnitCoordinates_eq (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    (L.reflectionRawParameterEquiv D i hi).toAlgHom.comp
      (L.reflectionUniversalUnitCoordinates D i) = L.reflectionRawUnitCoordinates D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  apply (QuadraticOrthogonal.represented (T := B)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).injective
  exact (L.reflectionUniversalUnitCoordinates_natural D i
    (T := B) (L.reflectionRawParameterEquiv D i hi).toAlgHom).trans
      ((L.reflectionRawUnitPoint_eq D i hi).trans
        (Equiv.apply_symm_apply (QuadraticOrthogonal.represented (T := B)
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i))
          (L.reflectionRawUnitPoint D i)).symm)

/-- The raw point factors through the entire target nilradical. -/
def reflectionRawReducedUnitCoordinates (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.residualReducedQuadraticRing D i →ₐ[κ] B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.reflectionOpenBaseChange_domain D i hi κ
  exact L.residualReducedQuadraticPointCoordinates D i B (L.reflectionRawUnitPoint D i)

/-- The full inclusion recovers the entire raw coordinate map. -/
theorem reflectionRawReducedUnitCoordinates_full (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    (L.reflectionRawReducedUnitCoordinates D i hi).comp
      (L.residualReducedQuadraticQuotient D i) = L.reflectionRawUnitCoordinates D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.reflectionOpenBaseChange_domain D i hi κ
  exact L.residualReducedQuadraticPointCoordinates_comp D i B (L.reflectionRawUnitPoint D i)

/-- The entire quotient and full coordinate equality determine the reduced coordinates. -/
theorem reflectionRawReducedUnitCoordinates_eq (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    (L.reflectionRawParameterEquiv D i hi).toAlgHom.comp
      (L.reflectionUniversalReducedUnitCoordinates D i) =
        L.reflectionRawReducedUnitCoordinates D i hi := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  have hcomp : ((L.reflectionRawParameterEquiv D i hi).toAlgHom.comp
      (L.reflectionUniversalReducedUnitCoordinates D i)).comp
      (L.residualReducedQuadraticQuotient D i) =
    (L.reflectionRawReducedUnitCoordinates D i hi).comp
      (L.residualReducedQuadraticQuotient D i) := by
    rw [AlgHom.comp_assoc, L.reflectionUniversalReducedUnitCoordinates_full,
      L.reflectionRawReducedUnitCoordinates_full, L.reflectionRawUnitCoordinates_eq D i hi]
  apply AlgHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun hcomp x

/-- The raw unit morphism has same reduced quadratic target. -/
def reflectionRawUnitMorphism (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    AffineEtaleReduction.affine (A := κ) B ⟶
      Over.mk (L.residualReducedQuadraticProjection D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.reflectionReducedCoordinatesMorphism D i
    (L.reflectionRawReducedUnitCoordinates D i hi)

variable [IsAdicComplete (maximalIdeal A) A]

/-- Same Iso pulls the unit morphism back to the entire raw unit map. -/
theorem reflectionRawUnitMorphism_eq (hi : i ∈ L.residualIndices D) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    (L.reflectionRawParameterIso D i hi).hom ≫ L.reflectionUniversalUnitMorphism D i =
      L.reflectionRawUnitMorphism D i hi := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  rw [L.reflectionRawParameterIso_hom]
  change AffineEtaleReduction.affineMap (A := κ)
    (L.reflectionRawParameterEquiv D i hi).toAlgHom ≫
    AffineEtaleReduction.affineMap (A := κ) (L.reflectionUniversalReducedUnitCoordinates D i) =
      AffineEtaleReduction.affineMap (A := κ) (L.reflectionRawReducedUnitCoordinates D i hi)
  rw [← AffineEtaleReduction.affineMap_comp, L.reflectionRawReducedUnitCoordinates_eq D i hi]

/-- Entire raw family followed by phi is the raw unit supported in factor i. -/
theorem reflectionRawPhi_literal_unit (hi : i ∈ L.residualIndices D) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionRawFamilyPoint D i m ≫ L.residualProductMap D m hm =
      L.reflectionRawUnitMorphism D i hi ≫ L.residualSupportedFactor D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [L.reflectionRawPhi_product_iso D i m hi hm,
    ← Category.assoc, L.reflectionRawUnitMorphism_eq D i hi]

end LocalDensityMass.BasedLattice
