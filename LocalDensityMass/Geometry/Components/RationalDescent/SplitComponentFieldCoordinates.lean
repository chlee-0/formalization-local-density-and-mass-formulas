import LocalDensityMass.Geometry.Components.RationalDescent.ComponentSplitCoordinateFieldChange
import LocalDensityMass.Geometry.Components.RationalDescent.GeometricComponentFieldEquiv

/-! Same component equivalence recovers the entire extended split
comparison. New idempotents and all tensor coefficients are retained. -/
noncomputable section
open TopologicalSpace Topology CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]

local instance oldRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance oldComponentsFinite : Finite (L.geometricComponents D m) :=
  L.geometricComponents_finite D m
local instance newComponentsFinite : Finite (L.extendedGeometricComponents D m E) :=
  L.extendedGeometricComponents_finite D m E
local instance oldComponentsFintype : Fintype (L.geometricComponents D m) := Fintype.ofFinite _
local instance newComponentsFintype : Fintype (L.extendedGeometricComponents D m E) := Fintype.ofFinite _
local instance oldComponentsDiscrete : DiscreteTopology (L.geometricComponents D m) :=
  L.geometricComponents_discrete D m
local instance newComponentsDiscrete : DiscreteTopology (L.extendedGeometricComponents D m E) :=
  connectedComponents_discrete _

/-- Genuine entire further geometric coordinate ring. -/
abbrev extendedGeometricComponentRing : Type u :=
  E ⊗[AlgebraicClosure κ] L.geometricComponentRing D m

/-- Its component idempotents belong to that entire extended ring. -/
def extendedGeometricComponentIdempotent
    (c : L.extendedGeometricComponents D m E) : L.extendedGeometricComponentRing D m E :=
  FiniteComponentIdempotents.idempotent ConnectedComponents.mk ConnectedComponents.continuous_coe c

/-- Every new idempotent is EXACTLY the scalar inclusion of its old class. -/
theorem extendedGeometricComponentIdempotent_eq
    (c : L.extendedGeometricComponents D m E) :
    L.extendedGeometricComponentIdempotent D m E c =
      Algebra.TensorProduct.includeRight (R := AlgebraicClosure κ) (A := E)
        (L.geometricComponentIdempotent D m (L.geometricComponentsFieldEquiv D m E c)) :=
  ComponentSplitField.idempotent_eq (L.geometricPrimeComponent D m)
    (L.geometricPrimeComponent_continuous D m)
    ConnectedComponents.mk ConnectedComponents.continuous_coe
    (L.geometricComponentsFieldEquiv D m E)
    (fun p => L.geometricComponentsFieldEquiv_prime D m E p) c

/-- Split function algebra indexed by all extended component classes. -/
abbrev extendedSplitComponentAlgebra : Type u :=
  L.extendedGeometricComponents D m E → E

/-- Full idempotent comparison of the extended geometric source. -/
def extendedSplitComponentCoordinateMap :
    L.extendedSplitComponentAlgebra D m E →ₐ[E]
      L.extendedGeometricComponentRing D m E :=
  GeometricSplitComparison.comparison (K := E)
    (R := L.extendedGeometricComponentRing D m E)

theorem extendedSplitComponentCoordinateMap_apply
    (f : L.extendedSplitComponentAlgebra D m E) :
    L.extendedSplitComponentCoordinateMap D m E f =
      ∑ c, algebraMap E (L.extendedGeometricComponentRing D m E) (f c) *
        L.extendedGeometricComponentIdempotent D m E c := rfl

/-- Same class equivalence gives E-algebra scalar recovery. -/
def splitComponentFieldRecovery :
    E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m ≃ₐ[E]
      L.extendedSplitComponentAlgebra D m E :=
  ComponentSplitField.recovery (L.geometricComponentsFieldEquiv D m E)

theorem splitComponentFieldRecovery_tmul (a : E) (f : L.splitComponentAlgebra D m)
    (c : L.extendedGeometricComponents D m E) :
    L.splitComponentFieldRecovery D m E (a ⊗ₜ[AlgebraicClosure κ] f) c =
      a * algebraMap (AlgebraicClosure κ) E (f (L.geometricComponentsFieldEquiv D m E c)) :=
  ComponentSplitField.recovery_tmul _ _ _ _

/-- Entire extended comparison is the same old scalar extension, on all tensors. -/
theorem extendedSplitComponentCoordinateMap_square
    (z : E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m) :
    L.extendedSplitComponentCoordinateMap D m E (L.splitComponentFieldRecovery D m E z) =
      Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure κ) E)
        (L.splitComponentCoordinateMap D m) z :=
  ComponentSplitField.coordinate_square (L.geometricPrimeComponent D m)
    (L.geometricPrimeComponent_continuous D m)
    ConnectedComponents.mk ConnectedComponents.continuous_coe
    (L.geometricComponentsFieldEquiv D m E)
    (fun p => L.geometricComponentsFieldEquiv_prime D m E p) z

/-- The extended comparison is actually injective on the whole function algebra. -/
theorem extendedSplitComponentCoordinateMap_injective :
    Function.Injective (L.extendedSplitComponentCoordinateMap D m E) :=
  GeometricSplitComparison.comparison_injective (K := E)
    (R := L.extendedGeometricComponentRing D m E)

/-- Extended split target remains finite-etale over every further field. -/
theorem extendedSplitComponentAlgebra_finiteEtale :
    Module.Finite E (L.extendedSplitComponentAlgebra D m E) ∧
      Algebra.Etale E (L.extendedSplitComponentAlgebra D m E) :=
  FiniteComponentIdempotents.split_finiteEtale

/-- If the NEW field is closed, every finite-etale target has a unique
full factor through its split comparison, now identified with old scalar extension. -/
theorem extendedGeometricFiniteEtale_existsUnique [IsAlgClosed E]
    (T : Type u) [CommRing T] [Algebra E T] [Module.Finite E T] [Algebra.Etale E T]
    (φ : T →ₐ[E] L.extendedGeometricComponentRing D m E) :
    ∃! ψ : T →ₐ[E] L.extendedSplitComponentAlgebra D m E,
      (L.extendedSplitComponentCoordinateMap D m E).comp ψ = φ := by
  unfold extendedSplitComponentCoordinateMap extendedSplitComponentAlgebra
  exact GeometricSplitComparison.finiteEtale_existsUnique (K := E)
    (R := L.extendedGeometricComponentRing D m E) (T := T) φ

/-- E-algebra scalar extension of the same comparison. -/
def splitComponentFieldCoordinateMap :
    E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m →ₐ[E]
      L.extendedGeometricComponentRing D m E :=
  ComponentSplitField.scalarMap (K := E) (L.splitComponentCoordinateMap D m)

/-- Entire true E-algebra square identifies new comparison and map. -/
theorem splitComponentFieldCoordinateMap_square :
    (L.extendedSplitComponentCoordinateMap D m E).comp
      (L.splitComponentFieldRecovery D m E).toAlgHom =
      L.splitComponentFieldCoordinateMap D m E := by
  apply AlgHom.ext
  exact L.extendedSplitComponentCoordinateMap_square D m E

/-- Every genuine finite-etale target over a further CLOSED field factors
uniquely through the literal OLD scalar comparison, not a replaced quotient map. -/
theorem splitComponentFieldFiniteEtale_existsUnique [IsAlgClosed E]
    (T : Type u) [CommRing T] [Algebra E T] [Module.Finite E T] [Algebra.Etale E T]
    (φ : T →ₐ[E] L.extendedGeometricComponentRing D m E) :
    ∃! χ : T →ₐ[E] E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m,
      (L.splitComponentFieldCoordinateMap D m E).comp χ = φ := by
  obtain ⟨ψ, hψ, huniq⟩ := L.extendedGeometricFiniteEtale_existsUnique D m E T φ
  let r := L.splitComponentFieldRecovery D m E
  let χ := r.symm.toAlgHom.comp ψ
  have hχ : (L.splitComponentFieldCoordinateMap D m E).comp χ = φ := by
    apply AlgHom.ext
    intro t
    rw [AlgHom.comp_apply]
    rw [← AlgHom.congr_fun (L.splitComponentFieldCoordinateMap_square D m E)]
    change L.extendedSplitComponentCoordinateMap D m E (r (r.symm (ψ t))) = φ t
    rw [r.apply_symm_apply]
    exact AlgHom.congr_fun hψ t
  refine ⟨χ, hχ, ?_⟩
  intro χ' hχ'
  have hh : (L.extendedSplitComponentCoordinateMap D m E).comp
      (r.toAlgHom.comp χ') = φ := by
    apply AlgHom.ext
    intro t
    change L.extendedSplitComponentCoordinateMap D m E (r (χ' t)) = φ t
    change ((L.extendedSplitComponentCoordinateMap D m E).comp
      (L.splitComponentFieldRecovery D m E).toAlgHom) (χ' t) = φ t
    rw [L.splitComponentFieldCoordinateMap_square]
    exact AlgHom.congr_fun hχ' t
  have he := huniq (r.toAlgHom.comp χ') hh
  apply AlgHom.ext
  intro t
  apply r.injective
  change r (χ' t) = r (r.symm (ψ t))
  rw [r.apply_symm_apply]
  exact AlgHom.congr_fun he t

/-- Spec square retains the same entire extended comparison. -/
def splitComponentFieldCoordinateMapSpecSquare :=
  ComponentSplitSpec.square (k := E)
    (B := E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m)
    (S := L.extendedSplitComponentAlgebra D m E)
    (R := L.extendedGeometricComponentRing D m E)
    (L.extendedSplitComponentCoordinateMap D m E)
    (L.splitComponentFieldRecovery D m E).toAlgHom
    (L.splitComponentFieldCoordinateMap D m E)
    (L.splitComponentFieldCoordinateMap_square D m E)

/-- The entire scalar comparison preserves its literal E-structure projection. -/
theorem splitComponentFieldCoordinateMap_spec_structure :
    Spec.map (CommRingCat.ofHom (R := E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m)
      (S := L.extendedGeometricComponentRing D m E) (L.splitComponentFieldCoordinateMap D m E).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E
        (E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m))) =
    Spec.map (CommRingCat.ofHom (R := E) (S := L.extendedGeometricComponentRing D m E)
      (algebraMap E (L.extendedGeometricComponentRing D m E))) := by
  have h : (L.splitComponentFieldCoordinateMap D m E).toRingHom.comp
      (algebraMap E (E ⊗[AlgebraicClosure κ] L.splitComponentAlgebra D m)) =
      algebraMap E (L.extendedGeometricComponentRing D m E) := by
    ext a
    exact (L.splitComponentFieldCoordinateMap D m E).commutes a
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end LocalDensityMass.BasedLattice
