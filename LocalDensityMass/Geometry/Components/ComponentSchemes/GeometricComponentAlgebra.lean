import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteComponentIdempotents
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup

/-! Split geometric component algebra and quotient coordinates.
The index is same old component classes of the geometric fibre.
Descent to residue κ, group-scheme laws and faithful flatness are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The right tensor algebra of the same geometric source fibre. -/
abbrev geometricComponentRing (m : ℕ) : Type u :=
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  (L.geometricDilatationStage D m).carrier ⊗[A] AlgebraicClosure κ

/-- Genuine field scalars on that literal right tensor algebra. -/
def geometricComponentRingAlgebra (m : ℕ) :
    Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.rightAlgebra

/-- Same pullback-to-tensor Spec isomorphism, with scalar map. -/
def geometricComponentSpecIso (m : ℕ) :
    L.geometricFiber D m ≅ Spec (CommRingCat.of (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact pullbackSpecIso A _ _

/-- The tensor prime has exactly its old geometric component class. -/
def geometricPrimeComponent (m : ℕ) :
    PrimeSpectrum (L.geometricComponentRing D m) → L.geometricComponents D m :=
  fun p => L.geometricComponentClass D m ((L.geometricComponentSpecIso D m).inv p)

/-- Continuity, from the Spec iso and old quotient map. -/
theorem geometricPrimeComponent_continuous (m : ℕ) :
    Continuous (L.geometricPrimeComponent D m) :=
  ConnectedComponents.continuous_coe.comp (L.geometricComponentSpecIso D m).inv.continuous

/-- Every old component is attained by the tensor prime map. -/
theorem geometricPrimeComponent_surjective (m : ℕ) :
    Function.Surjective (L.geometricPrimeComponent D m) :=
  ConnectedComponents.surjective_coe.comp
    (L.geometricComponentSpecIso D m).inv.homeomorph.surjective

/-- Old component topology is discrete by its derived finiteness. -/
theorem geometricComponents_discrete (m : ℕ) :
    DiscreteTopology (L.geometricComponents D m) := by
  letI := L.geometricComponents_finite D m
  exact connectedComponents_discrete _

/-- Ring idempotent corresponding to each same old geometric component. -/
def geometricComponentIdempotent (m : ℕ)
    (c : L.geometricComponents D m) : L.geometricComponentRing D m := by
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.idempotent (L.geometricPrimeComponent D m)
    (L.geometricPrimeComponent_continuous D m) c

/-- Whole fibre/basic-open equality for every component. -/
theorem geometricComponentIdempotent_not_mem (m : ℕ)
    (c : L.geometricComponents D m)
    (p : PrimeSpectrum (L.geometricComponentRing D m)) :
    L.geometricComponentIdempotent D m c ∉ p.asIdeal ↔
      L.geometricPrimeComponent D m p = c := by
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.idempotent_not_mem _ _ _ _

/-- Complete orthogonal source idempotents are derived from the entire partition. -/
theorem geometricComponentIdempotents_complete (m : ℕ) :
    letI := L.geometricComponents_finite D m
    letI := Fintype.ofFinite (L.geometricComponents D m)
    CompleteOrthogonalIdempotents (L.geometricComponentIdempotent D m) := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.idempotents_complete _ _

/-- The split geometric component algebra, indexed by same old classes. -/
abbrev splitComponentAlgebra (m : ℕ) : Type u :=
  L.geometricComponents D m → AlgebraicClosure κ

/-- Finite etaleness over the geometric field, with finite index derived. -/
theorem splitComponentAlgebra_finiteEtale (m : ℕ) :
    Module.Finite (AlgebraicClosure κ) (L.splitComponentAlgebra D m) ∧
      Algebra.Etale (AlgebraicClosure κ) (L.splitComponentAlgebra D m) := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  letI := L.geometricComponentRingAlgebra D m
  exact FiniteComponentIdempotents.split_finiteEtale (C := L.geometricComponents D m)

/-- Component-coordinate map from the split finite etale algebra. -/
def splitComponentCoordinateMap (m : ℕ) :
    letI := L.geometricComponentRingAlgebra D m
    L.splitComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      L.geometricComponentRing D m := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.splitAlgebraMap (L.geometricPrimeComponent D m)
    (L.geometricPrimeComponent_continuous D m)

/-- Every coefficient is retained in the finite component sum. -/
theorem splitComponentCoordinateMap_apply (m : ℕ)
    (f : L.splitComponentAlgebra D m) :
    letI := L.geometricComponentRingAlgebra D m
    letI := L.geometricComponents_finite D m
    letI := Fintype.ofFinite (L.geometricComponents D m)
    L.splitComponentCoordinateMap D m f =
      ∑ c, algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) (f c) *
        L.geometricComponentIdempotent D m c := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  rfl

/-- The literal geometric component target SCHEME, not a descended κ-model. -/
def splitComponentScheme (m : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (L.splitComponentAlgebra D m))

/-- The geometric source-to-split-component scheme morphism. -/
def splitComponentSchemeMap (m : ℕ) :
    L.geometricFiber D m ⟶ L.splitComponentScheme D m := by
  letI := L.geometricComponentRingAlgebra D m
  exact (L.geometricComponentSpecIso D m).hom ≫
    Spec.map (CommRingCat.ofHom (L.splitComponentCoordinateMap D m).toRingHom)

/-- Entire split-coordinate map is injective by class coverage. -/
theorem splitComponentCoordinateMap_injective (m : ℕ) :
    letI := L.geometricComponentRingAlgebra D m
    Function.Injective (L.splitComponentCoordinateMap D m) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.splitAlgebraMap_injective _ _
    (L.geometricPrimeComponent_surjective D m)

/-- Split target prime indexed by each same old component class. -/
def splitComponentPrime (m : ℕ) (c : L.geometricComponents D m) :
    L.splitComponentScheme D m := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact FiniteComponentIdempotents.splitPrimePoint c

/-- Distinct same source classes remain distinct target primes. -/
theorem splitComponentPrime_injective (m : ℕ) :
    Function.Injective (L.splitComponentPrime D m) := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact FiniteComponentIdempotents.splitPrimePoint_injective

/-- Every geometric point has its old component as the
entire split target prime. No finite field-point-only identification. -/
theorem splitComponentSchemeMap_point (m : ℕ) (x : L.geometricFiber D m) :
    L.splitComponentSchemeMap D m x =
      L.splitComponentPrime D m (L.geometricComponentClass D m x) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  change PrimeSpectrum.comap
    (FiniteComponentIdempotents.splitAlgebraMap (K := AlgebraicClosure κ) (L.geometricPrimeComponent D m)
      (L.geometricPrimeComponent_continuous D m)).toRingHom
    ((L.geometricComponentSpecIso D m).hom x) = _
  have hp := FiniteComponentIdempotents.splitAlgebraMap_comap (k := AlgebraicClosure κ)
    (L.geometricPrimeComponent D m) (L.geometricPrimeComponent_continuous D m)
    ((L.geometricComponentSpecIso D m).hom x)
  have he : L.geometricPrimeComponent D m ((L.geometricComponentSpecIso D m).hom x) =
      L.geometricComponentClass D m x := by
    exact congrArg (L.geometricComponentClass D m)
      (congrArg (fun f : L.geometricFiber D m ⟶ L.geometricFiber D m => f x)
        (L.geometricComponentSpecIso D m).hom_inv_id)
  exact hp.trans (congrArg (L.splitComponentPrime D m) he)

/-- Exact component equality is equality of geometric scheme images. -/
theorem splitComponentSchemeMap_eq_iff (m : ℕ) (x y : L.geometricFiber D m) :
    L.splitComponentSchemeMap D m x = L.splitComponentSchemeMap D m y ↔
      L.geometricComponentClass D m x = L.geometricComponentClass D m y := by
  rw [splitComponentSchemeMap_point, splitComponentSchemeMap_point]
  exact (L.splitComponentPrime_injective D m).eq_iff

/-- Literal field structure morphism of the constructed split component target. -/
def splitComponentProjection (m : ℕ) :
    L.splitComponentScheme D m ⟶ Spec (CommRingCat.of (AlgebraicClosure κ)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m)))

/-- The finite-etale target algebra gives a smooth scheme structure. -/
theorem splitComponentProjection_smooth (m : ℕ) :
    Smooth (L.splitComponentProjection D m) := by
  letI := (L.splitComponentAlgebra_finiteEtale D m).2
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- The target structure morphism is finite from its algebra. -/
theorem splitComponentProjection_finite (m : ℕ) :
    IsFinite (L.splitComponentProjection D m) := by
  letI := (L.splitComponentAlgebra_finiteEtale D m).1
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- Every split target prime is a same component class. -/
theorem splitComponentPrime_surjective (m : ℕ) :
    Function.Surjective (L.splitComponentPrime D m) := by
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact FiniteComponentIdempotents.splitPrimePoint_surjective

/-- True class-to-target-point equivalence, retaining the entire map. -/
def splitComponentClassesEquiv (m : ℕ) :
    L.geometricComponents D m ≃ L.splitComponentScheme D m :=
  Equiv.ofBijective (L.splitComponentPrime D m)
    ⟨L.splitComponentPrime_injective D m, L.splitComponentPrime_surjective D m⟩

/-- The source scheme map is surjective on all geometric points. -/
theorem splitComponentSchemeMap_surjective (m : ℕ) :
    Function.Surjective (L.splitComponentSchemeMap D m) := by
  intro z
  obtain ⟨c, rfl⟩ := L.splitComponentPrime_surjective D m z
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
  refine ⟨x, ?_⟩
  rw [splitComponentSchemeMap_point]
  exact congrArg (L.splitComponentPrime D m) hx

/-- The entire source-to-component morphism retains the field projection. -/
theorem splitComponentSchemeMap_structure (m : ℕ) :
    L.splitComponentSchemeMap D m ≫ L.splitComponentProjection D m =
      (L.geometricModelGroup D m).hom := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  have h : (L.splitComponentCoordinateMap D m).toRingHom.comp
      (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m)) =
      algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
    ext k
    exact (L.splitComponentCoordinateMap D m).commutes k
  change ((L.geometricComponentSpecIso D m).hom ≫ Spec.map
    (CommRingCat.ofHom (L.splitComponentCoordinateMap D m).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure κ)
        (L.splitComponentAlgebra D m))) = _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact pullbackSpecIso_hom_snd A _ _

/-- The split target and morphism live over the same geometric field. -/
def splitComponentOver (m : ℕ) : Over (Spec (CommRingCat.of (AlgebraicClosure κ))) :=
  Over.mk (L.splitComponentProjection D m)

/-- Comparison over the field. No group law or base-change certificate. -/
def splitComponentMapOver (m : ℕ) :
    L.geometricModelGroup D m ⟶ L.splitComponentOver D m :=
  Over.homMk (L.splitComponentSchemeMap D m)
    (L.splitComponentSchemeMap_structure D m)

/-- Finite ABSTRACT group and target scheme points have same old classes.
This is a set equivalence. No target group-scheme law is inferred. -/
def splitComponentGroupPointEquiv (m : ℕ) :
    L.geometricComponentGroup D m ≃ L.splitComponentScheme D m :=
  (L.componentClassesEquiv D m).trans (L.splitComponentClassesEquiv D m)

/-- Entire field-point/component/scheme diagram for the retained group. -/
theorem splitComponentSchemeMap_group_point (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.splitComponentSchemeMap D m (p.left (closedPoint (AlgebraicClosure κ))) =
      L.splitComponentGroupPointEquiv D m (L.componentProjection D m p) := by
  exact (L.splitComponentSchemeMap_point D m (p.left (closedPoint (AlgebraicClosure κ)))).trans
    (congrArg (L.splitComponentPrime D m) (L.componentClassesEquiv_projection D m p).symm)

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

/-- Every smooth-target reflected reduction has the same target
prime. Complete-DVR supported-family independence is retained, not assumed. -/
theorem splitComponentSchemeMap_reflection (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.splitComponentSchemeMap D m (L.geometricReflectionPoint D m j S ρ p z) =
      L.splitComponentPrime D m (L.canonicalSourceReflectionClass D m j hj) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p z
  rw [splitComponentSchemeMap_point,
    L.reflection_component_eq_canonical D m j hj S ρ p z]

/-- Etale targets derive Smooth and retain all reflection values. -/
theorem splitComponentSchemeMap_etale_reflection (m j : ℕ) (hj : j ∈ L.residualIndices D)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Etale A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S)
      (z : Spec (CommRingCat.of (AlgebraicClosure κ))),
    L.splitComponentSchemeMap D m (L.geometricReflectionPoint D m j S ρ p z) =
      L.splitComponentPrime D m (L.canonicalSourceReflectionClass D m j hj) :=
  L.splitComponentSchemeMap_reflection D m j hj S

end Reflections
end LocalDensityMass.BasedLattice
