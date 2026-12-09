import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentUniversal
import LocalDensityMass.Foundations.FlatDescent.ResidueCoordinateDescent
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentProductScalarRecovery

/-! Unique finite-etale algebra factors for same descended source
comparison. Geometric splitting and invariant descent are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Tensor Spec identifies same old geometric component space. -/
def componentPrimeHomeomorph (m : ℕ) :
    L.geometricFiber D m ≃ₜ PrimeSpectrum (L.geometricComponentRing D m) :=
  (L.geometricComponentSpecIso D m).schemeIsoToHomeo

/-- The generic full idempotent comparison is EXACTLY the retained map. -/
theorem componentUniversalComparison (m : ℕ) :
    letI := L.geometricComponents_finite D m
    letI := L.geometricComponentRingAlgebra D m
    SplitComponentUniversal.comparison (L.componentPrimeHomeomorph D m) =
      L.splitComponentCoordinateMap D m := rfl

/-- Every finite-etale geometric algebra map has a unique full factor
through the same old geometric component coordinates, with no certificate. -/
theorem geometricFiniteEtale_existsUnique (m : ℕ) (T : Type u)
    [CommRing T] [Algebra (AlgebraicClosure κ) T]
    [Module.Finite (AlgebraicClosure κ) T] [Algebra.Etale (AlgebraicClosure κ) T]
    (φ : letI := L.geometricComponentRingAlgebra D m
      T →ₐ[AlgebraicClosure κ] L.geometricComponentRing D m) :
    letI := L.geometricComponentRingAlgebra D m
    ∃! ψ : T →ₐ[AlgebraicClosure κ] L.splitComponentAlgebra D m,
      (L.splitComponentCoordinateMap D m).comp ψ = φ := by
  letI := L.geometricComponents_finite D m
  letI := L.geometricComponentRingAlgebra D m
  rw [← componentUniversalComparison]
  exact SplitComponentUniversal.finiteEtale_existsUnique_factor
    (L.componentPrimeHomeomorph D m) φ

/-- A residue coordinate with a geometric component preimage
has an invariant preimage; semilinear naturality proves its fixedness. -/
theorem residueComponent_preimage_of_geometric (m : ℕ)
    (s : L.componentResidueRing D m) (f : L.splitComponentAlgebra D m)
    (hf : letI := L.componentResidueRingAlgebra D m
      letI := L.geometricComponentRingKappaAlgebra D m
      L.splitComponentCoordinateMapKappa D m f = L.residueCoordinateInclusion D m s) :
    letI := L.componentResidueRingAlgebra D m
    ∃ b : L.invariantComponentAlgebra D m, L.residueComponentCoordinateMap D m b = s := by
  letI := L.componentResidueRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  have hfixed : f ∈ L.invariantComponentAlgebra D m := by
    intro σ
    apply L.splitComponentCoordinateMap_injective D m
    have hn := AlgHom.congr_fun (L.splitComponentCoordinateMapKappa_scalar D m σ) f
    change (L.componentTensorScalarAlgEquiv D m σ)
      (L.splitComponentCoordinateMapKappa D m f) =
        L.splitComponentCoordinateMapKappa D m (L.splitComponentScalarEquiv D m σ f) at hn
    rw [hf, L.residueCoordinateInclusion_fixed D m s σ] at hn
    exact hn.symm.trans hf.symm
  refine ⟨⟨f, hfixed⟩, ?_⟩
  apply L.residueCoordinateInclusion_injective D m
  rw [residueComponentCoordinateMap_geometric]
  exact hf

/-- Every coefficient of every finite-etale κ map has an B
preimage, obtained from true geometric splitting and derived invariant descent. -/
theorem residueFiniteEtale_coefficient_preimage (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m) (t : T) :
    letI := L.componentResidueRingAlgebra D m
    ∃ b : L.invariantComponentAlgebra D m,
      L.residueComponentCoordinateMap D m b = φ t := by
  letI := L.componentResidueRingAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  let Φ : AlgebraicClosure κ ⊗[κ] T →ₐ[AlgebraicClosure κ] L.geometricComponentRing D m :=
    (L.residueTensorEquiv D m).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure κ) (AlgebraicClosure κ)) φ)
  obtain ⟨ψ, hψ, _⟩ := L.geometricFiniteEtale_existsUnique D m
    (AlgebraicClosure κ ⊗[κ] T) Φ
  apply L.residueComponent_preimage_of_geometric D m (φ t) (ψ (1 ⊗ₜ[κ] t))
  have hh := AlgHom.congr_fun hψ (1 ⊗ₜ[κ] t)
  change L.splitComponentCoordinateMap D m (ψ (1 ⊗ₜ[κ] t)) =
    (L.residueTensorEquiv D m) (1 ⊗ₜ[κ] φ t)
  simp only [AlgHom.comp_apply, Φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hh
  exact hh

/-- κ-algebra factor, from internally proved entire preimages. -/
def residueFiniteEtaleFactor (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m) :
    T →ₐ[κ] L.invariantComponentAlgebra D m := by
  letI := L.componentResidueRingAlgebra D m
  exact ComponentProductScalar.liftThrough (L.residueComponentCoordinateMap D m)
    (L.residueComponentCoordinateMap_injective D m) φ
    (L.residueFiniteEtale_coefficient_preimage D m T φ)

/-- Entire coordinate factorization retains the same map. -/
theorem residueFiniteEtaleFactor_comp (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    (L.residueComponentCoordinateMap D m).comp (L.residueFiniteEtaleFactor D m T φ) = φ := by
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro t
  exact ComponentProductScalar.liftThrough_apply (L.residueComponentCoordinateMap D m)
    (L.residueComponentCoordinateMap_injective D m) φ
    (L.residueFiniteEtale_coefficient_preimage D m T φ) t

/-- Unique entire κ-algebra factor for every finite-etale target. -/
theorem residueFiniteEtale_existsUnique (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    (φ : letI := L.componentResidueRingAlgebra D m
      T →ₐ[κ] L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    ∃! ψ : T →ₐ[κ] L.invariantComponentAlgebra D m,
      (L.residueComponentCoordinateMap D m).comp ψ = φ := by
  letI := L.componentResidueRingAlgebra D m
  refine ⟨L.residueFiniteEtaleFactor D m T φ, L.residueFiniteEtaleFactor_comp D m T φ, ?_⟩
  intro ψ hψ
  apply AlgHom.ext
  intro t
  apply L.residueComponentCoordinateMap_injective D m
  exact (AlgHom.congr_fun hψ t).trans
    (AlgHom.congr_fun (L.residueFiniteEtaleFactor_comp D m T φ) t).symm

end LocalDensityMass.BasedLattice
