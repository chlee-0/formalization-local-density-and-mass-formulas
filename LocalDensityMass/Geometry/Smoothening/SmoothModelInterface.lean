import LocalDensityMass.Geometry.Components.ReflectionAndDickson.NaiveReflection

/-! An formulation for source eq2a. Its existence is an open manuscript
obligation. No instance, axiom or smooth orthogonal model is supplied here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] {n : ℕ}

/-- Only the smooth-model lifting formulation, not a construction or group/model identification.
The last field is precisely the unresolved eq2a universal property. -/
structure SmoothLiftInterface (H : Matrix (Fin n) (Fin n) A) where
  model : Scheme.{u}
  structureMap : model ⟶ Spec (CommRingCat.of A)
  smooth : Smooth structureMap
  locallyOfFiniteType : LocallyOfFiniteType structureMap
  quasiCompact : QuasiCompact structureMap
  comparison : model ⟶ scheme H
  comparison_over : comparison ≫ projection H = structureMap
  lift_unique : ∀ (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of A)),
    Smooth s → LocallyOfFiniteType s → QuasiCompact s → ∀ f : X ⟶ scheme H,
    f ≫ projection H = s →
      ∃! g : X ⟶ model, g ≫ comparison = f ∧ g ≫ structureMap = s
end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
universe u v
variable {A : Type u} {F : Type v} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- Conditional source prop4a lift: all reflection-open geometry and the naive
morphism are proved. The explicit eq2a formulation is the remaining input. -/
theorem existsUnique_reflectionModelLift (G : NaiveOrthogonal.SmoothLiftInterface L.gram) :
    ∃! g : L.reflectionOpenScheme π i hπ ⟶ G.model,
      g ≫ G.comparison = L.reflectionNaiveMorphism π i hπ ∧
        g ≫ G.structureMap = L.reflectionOpenProjection π i hπ := by
  exact G.lift_unique _ _ (L.reflectionOpenProjection_smooth π i hπ)
    (L.reflectionOpenProjection_locallyOfFiniteType π i hπ)
    (L.reflectionOpenProjection_quasiCompact π i hπ) _
    (L.reflectionNaiveMorphism_over π i hπ)
end LocalDensityMass.BasedLattice
