import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelCoordinatesCore
import LocalDensityMass.Geometry.Components.RationalDescent.FiniteEtaleComponentQuotient

/-! Geometric identity component, quotient prime space and residue-to-geometric coefficient comparison. Lang remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance kernelGeometryRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelGeometryRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelGeometryResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelGeometryResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelGeometryOldFinite : Finite (L.geometricComponents D m) := L.geometricComponents_finite D m
local instance kernelGeometryOldFintype : Fintype (L.geometricComponents D m) := Fintype.ofFinite _
local instance kernelGeometryOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _
local instance kernelGeometryOldDiscrete : DiscreteTopology (L.geometricComponents D m) := L.geometricComponents_discrete D m
local instance kernelGeometryKappa : Algebra κ (L.geometricComponentRing D m) := L.geometricComponentRingKappaAlgebra D m

/-- Same identity component idempotent in the geometric source ring. -/
def identityGeometricIdempotent := L.geometricComponentIdempotent D m (L.componentIdentityClass D m)

/-- Literal old-closure identity component coordinate ring. -/
abbrev identityGeometricKernelRing := L.geometricComponentRing D m ⧸
  Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))

theorem identityGeometricIdempotent_idem : IsIdempotentElem (L.identityGeometricIdempotent D m) :=
  (L.geometricComponentIdempotents_complete D m).idem _

/-- Every prime lies in this basic open exactly when its class is identity. -/
theorem identityGeometricIdempotent_not_mem (p : PrimeSpectrum (L.geometricComponentRing D m)) :
    L.identityGeometricIdempotent D m ∉ p.asIdeal ↔
      L.geometricPrimeComponent D m p = L.componentIdentityClass D m :=
  L.geometricComponentIdempotent_not_mem D m _ p

/-- Entire identity coefficient becomes its same geometric idempotent. -/
theorem identityResidueIdempotent_geometric :
    L.residueCoordinateInclusion D m (L.identityResidueIdempotent D m) =
      L.identityGeometricIdempotent D m := by
  change L.residueCoordinateInclusion D m
    (L.residueComponentCoordinateMap D m (L.identityComponentFunction D m)) = _
  rw [residueComponentCoordinateMap_geometric]
  change L.splitComponentCoordinateMap D m
    (Pi.single (L.componentIdentityClass D m) 1) = _
  exact FiniteComponentIdempotents.splitAlgebraMap_single _ _ _

/-- The identity basic open is connected because it is the connected-component fibre. -/
theorem identityGeometricBasicOpen_connected :
    _root_.IsConnected (PrimeSpectrum.basicOpen (L.identityGeometricIdempotent D m) :
      Set (PrimeSpectrum (L.geometricComponentRing D m))) := by
  obtain ⟨p₀,hp₀⟩ := L.geometricPrimeComponent_surjective D m (L.componentIdentityClass D m)
  let H := L.componentPrimeHomeomorph D m
  have he : (PrimeSpectrum.basicOpen (L.identityGeometricIdempotent D m) : Set _) =
      H '' connectedComponent (H.symm p₀) := by
    ext p
    change L.identityGeometricIdempotent D m ∉ p.asIdeal ↔ _
    rw [identityGeometricIdempotent_not_mem]
    constructor
    · intro hp
      refine ⟨H.symm p, ?_, H.apply_symm_apply p⟩
      apply ConnectedComponents.coe_eq_coe'.mp
      have hc := hp.trans hp₀.symm
      exact hc
    · rintro ⟨x,hx,rfl⟩
      have hc := ConnectedComponents.coe_eq_coe'.mpr hx
      change L.geometricPrimeComponent D m (H x) = L.componentIdentityClass D m
      have heq : L.geometricPrimeComponent D m (H x) = L.geometricPrimeComponent D m p₀ := by
        change ConnectedComponents.mk (H.symm (H x)) = ConnectedComponents.mk (H.symm p₀)
        rw [H.symm_apply_apply]
        exact hc
      exact heq.trans hp₀
  rw [he]
  exact (isConnected_connectedComponent).image H H.continuous.continuousOn

/-- The same full geometric kernel quotient is genuinely localized at the idempotent. -/
theorem identityGeometricKernel_localization :
    IsLocalization.Away (L.identityGeometricIdempotent D m) (L.identityGeometricKernelRing D m) :=
  IsLocalization.Away.quotient_of_isIdempotentElem (L.identityGeometricIdempotent_idem D m)

/-- Whole quotient-prime image is the same identity component basic open. -/
theorem identityGeometricKernel_prime_range :
    Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk
      (Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))))) =
        PrimeSpectrum.basicOpen (L.identityGeometricIdempotent D m) := by
  letI := L.identityGeometricKernel_localization D m
  exact PrimeSpectrum.localization_away_comap_range (L.identityGeometricKernelRing D m) _

/-- Geometric kernel scheme is connected, with the entire quotient topology. -/
theorem identityGeometricKernel_connected :
    ConnectedSpace (PrimeSpectrum (L.identityGeometricKernelRing D m)) := by
  letI := L.identityGeometricKernel_localization D m
  let f := PrimeSpectrum.comap (algebraMap (L.geometricComponentRing D m) (L.identityGeometricKernelRing D m))
  have hi := (PrimeSpectrum.localization_away_isOpenEmbedding (L.identityGeometricKernelRing D m)
    (L.identityGeometricIdempotent D m)).toIsInducing
  have hc : _root_.IsConnected (Set.range f) := by
    change _root_.IsConnected (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk
      (Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))))))
    rw [identityGeometricKernel_prime_range]
    exact L.identityGeometricBasicOpen_connected D m
  apply connectedSpace_iff_univ.mpr
  refine ⟨?_, ?_⟩
  · obtain ⟨x,⟨y,hy⟩⟩ := hc.nonempty
    exact ⟨y,Set.mem_univ _⟩
  · apply hi.isPreconnected_image.mp
    rw [Set.image_univ]
    exact hc.isPreconnected

/-- The same residue kernel has a true geometric coordinate extension on all coefficients. -/
def identityKernelGeometricMap : L.identityKernelRing D m →ₐ[κ] L.identityGeometricKernelRing D m := by
  let φ := (Ideal.Quotient.mkₐ κ (Ideal.span ({1-L.identityGeometricIdempotent D m} :
    Set (L.geometricComponentRing D m)))).comp (L.residueCoordinateInclusion D m)
  apply Ideal.Quotient.liftₐ _ φ
  change Ideal.span ({1-L.identityResidueIdempotent D m} : Set (L.componentResidueRing D m)) ≤ RingHom.ker φ.toRingHom
  rw [Ideal.span_le]
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  change (Ideal.Quotient.mkₐ κ _) (L.residueCoordinateInclusion D m (1-L.identityResidueIdempotent D m)) = 0
  rw [map_sub, map_one, identityResidueIdempotent_geometric]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem identityKernelGeometricMap_coefficients (r : L.componentResidueRing D m) :
    L.identityKernelGeometricMap D m (L.identityKernelQuotient D m r) =
      (Ideal.Quotient.mkₐ κ (Ideal.span ({1-L.identityGeometricIdempotent D m} :
        Set (L.geometricComponentRing D m)))) (L.residueCoordinateInclusion D m r) := rfl

section Complete
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Entire geometric smoothness is derived from the retained residue scalar equivalence. -/
theorem geometricComponentRing_smooth (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
  letI := L.componentResidueRing_smooth D m hm
  letI := Algebra.Smooth.baseChange κ (L.componentResidueRing D m) (AlgebraicClosure κ)
  exact Algebra.Smooth.of_equiv (L.residueTensorEquiv D m)

/-- Terminal same geometric identity-kernel quotient is smooth and connected, with no Lang assumption. -/
theorem identityGeometricKernel_smooth (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth (AlgebraicClosure κ) (L.identityGeometricKernelRing D m) := by
  letI := L.geometricComponentRing_smooth D m hm
  letI := L.identityGeometricKernel_localization D m
  letI := Algebra.Smooth.of_isLocalization_Away (L.identityGeometricIdempotent D m)
    (A := L.identityGeometricKernelRing D m)
  exact Algebra.Smooth.comp (AlgebraicClosure κ) (L.geometricComponentRing D m) (L.identityGeometricKernelRing D m)
end Complete
end LocalDensityMass.BasedLattice
