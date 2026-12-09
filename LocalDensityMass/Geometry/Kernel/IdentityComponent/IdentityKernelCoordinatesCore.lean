import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSmoothBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AugmentedIdempotentKernelCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueTestCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSchemeOperations

/-! Residue field identity kernel coordinates and terminal smoothness.
Entire augmentation ideals and every algebra test are retained. -/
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
local instance kernelSchemeRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelSchemeRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelSchemeResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelSchemeResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelSchemeInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) := L.componentTargetGroup D m
local instance kernelSchemeResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance schemeKernelSchemeResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance schemeKernelSchemeInvariantGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m
local instance kernelSchemeOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _

/-- Identity characteristic function belongs to the invariant algebra. -/
def identityComponentFunction : L.invariantComponentAlgebra D m := by
  refine ⟨Pi.single (L.componentIdentityClass D m) 1, ?_⟩
  apply (L.invariantComponentAlgebra_mem D m _).mpr
  intro σ c
  have hs : L.scalarComponentEquiv D m σ c = L.componentIdentityClass D m ↔
      c = L.componentIdentityClass D m := by
    constructor
    · intro h
      apply (L.scalarComponentEquiv D m σ).injective
      exact h.trans (L.componentIdentityClass_scalar D m σ).symm
    · intro h
      rw [h, componentIdentityClass_scalar]
  by_cases hc : c = L.componentIdentityClass D m
  · subst c
    rw [componentIdentityClass_scalar]
    simp only [Pi.single_eq_same, map_one]
  · have hsc : L.scalarComponentEquiv D m σ c ≠ L.componentIdentityClass D m := fun h => hc (hs.mp h)
    simp only [Pi.single_apply, if_neg hsc, if_neg hc, map_zero]

/-- All invariant identity coefficients, without replacing the component label. -/
theorem identityComponentFunction_apply (c : L.geometricComponents D m) :
    (L.identityComponentFunction D m).val c = if c = L.componentIdentityClass D m then 1 else 0 := by
  change Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ) (L.componentIdentityClass D m) 1 c = _
  simp only [Pi.single_apply]

/-- Same true counit evaluates the constructed identity function to one. -/
theorem identityComponentFunction_counit :
    L.invariantComponentCounit D m (L.identityComponentFunction D m) = 1 := by
  apply (algebraMap κ (AlgebraicClosure κ)).injective
  rw [invariantComponentCounit_coefficient, identityComponentFunction_apply, if_pos rfl, map_one]

/-- Entire invariant algebra multiplication restricts to counit coefficients on its identity function. -/
theorem identityComponentFunction_mul (b : L.invariantComponentAlgebra D m) :
    b * L.identityComponentFunction D m =
      algebraMap κ (L.invariantComponentAlgebra D m) (L.invariantComponentCounit D m b) *
        L.identityComponentFunction D m := by
  apply Subtype.ext
  ext c
  change b.val c * (L.identityComponentFunction D m).val c =
    algebraMap κ (AlgebraicClosure κ) (L.invariantComponentCounit D m b) *
      (L.identityComponentFunction D m).val c
  rw [identityComponentFunction_apply]
  by_cases hc : c = L.componentIdentityClass D m
  · rw [if_pos hc, mul_one, mul_one, hc, invariantComponentCounit_coefficient]
  · rw [if_neg hc, mul_zero, mul_zero]

/-- Identity idempotent in the same residue source ring. -/
def identityResidueIdempotent : L.componentResidueRing D m :=
  L.residueComponentCoordinateMap D m (L.identityComponentFunction D m)

theorem identityResidueIdempotent_idem : IsIdempotentElem (L.identityResidueIdempotent D m) :=
  (AugmentedIdempotentKernel.identity_idempotent (L.invariantComponentCounit D m)
    (L.identityComponentFunction D m) (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m)).map (L.residueComponentCoordinateMap D m)

/-- Entire identity augmentation ideal, not just field point vanishing. -/
theorem identityComponentAugmentationIdeal :
    RingHom.ker (L.invariantComponentCounit D m).toRingHom =
      Ideal.span ({1-L.identityComponentFunction D m} : Set (L.invariantComponentAlgebra D m)) :=
  AugmentedIdempotentKernel.augmentation_ker _ _ (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m)

/-- Same full Pi coordinate ideal is the identity-idempotent complement ideal. -/
theorem identityKernelIdeal :
    Ideal.map (L.residueComponentCoordinateMap D m).toRingHom
      (RingHom.ker (L.invariantComponentCounit D m).toRingHom) =
        Ideal.span ({1-L.identityResidueIdempotent D m} : Set (L.componentResidueRing D m)) :=
  AugmentedIdempotentKernel.coordinate_ideal _ _ (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m) _

/-- Residue field identity-kernel coordinate ring, retaining the entire quotient ideal. -/
abbrev identityKernelRing :=
  L.componentResidueRing D m ⧸ Ideal.span ({1-L.identityResidueIdempotent D m} : Set (L.componentResidueRing D m))

/-- Same kernel coordinate map, with all coefficients. -/
def identityKernelQuotient : L.componentResidueRing D m →ₐ[κ] L.identityKernelRing D m :=
  Ideal.Quotient.mkₐ κ _

/-- Entire extracted target counit is the same invariant evaluation. -/
theorem identityTargetCounit :
    AffineEtaleReduction.counit (A := κ) (L.invariantComponentAlgebra D m) =
      L.invariantComponentCounit D m := by
  apply AlgHom.ext
  intro b
  have he : CommRingCat.ofHom (AffineEtaleReduction.counit (A := κ)
      (L.invariantComponentAlgebra D m)).toRingHom =
        CommRingCat.ofHom (L.invariantComponentCounit D m).toRingHom := by
    apply Spec.map_injective
    exact (ComponentAffine.extracted_counit (k := κ) (B := L.invariantComponentAlgebra D m)).symm.trans
      (L.componentTargetGroup_unit D m)
  exact congrArg (fun z : CommRingCat.of (L.invariantComponentAlgebra D m) ⟶ CommRingCat.of κ => z b) he

/-- Same Pi group morphism, retaining its explicit affine base structures. -/
def identityPi :
    L.componentResidueObject D m ⟶ L.componentTargetObject D m :=
  L.residueComponentGroupMap D m

/-- Every algebra-test point factors through this ring iff its whole Pi value is the identity. -/
theorem identityKernel_point_iff {T : Type u} [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :
    p ≫ L.identityPi D m = 1 ↔
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) p (1-L.identityResidueIdempotent D m) = 0 := by
  let π : AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m) ⟶
      AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m) := L.identityPi D m
  change p ≫ π = 1 ↔ _
  have hc := AugmentedIdempotentKernel.factor_iff (L.invariantComponentCounit D m)
    (L.identityComponentFunction D m) (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m) (L.residueComponentCoordinateMap D m)
    (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p)
  have hu : AffineEtaleReduction.counit (A := κ) (L.invariantComponentAlgebra D m) =
      L.invariantComponentCounit D m := L.identityTargetCounit D m
  change p ≫ π = 1 ↔
    AffineEtaleReduction.coordinates (L.componentResidueRing D m) p
      (1-L.residueComponentCoordinateMap D m (L.identityComponentFunction D m)) = 0
  rw [← hc]
  rw [← (AffineEtaleReduction.coordinatesEquiv (L.invariantComponentAlgebra D m)).injective.eq_iff]
  change AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
    (p ≫ AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) =
      AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m) (1 : _ ⟶ _) ↔ _
  have he := AffineEtaleReduction.coordinates_comp (L.invariantComponentAlgebra D m)
    (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p)
    (AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m))
  rw [AffineEtaleReduction.affineMap_coordinates, AffineEtaleReduction.coordinates_affineMap] at he
  rw [he, AffineEtaleReduction.coordinates_one, hu]


/-- Kernel affine scheme and its inclusion. -/
def identityKernelObject := AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)
def identityKernelInclusion : L.identityKernelObject D m ⟶
    L.componentResidueObject D m :=
  AffineEtaleReduction.affineMap (L.identityKernelQuotient D m)

/-- Every affine kernel point has a UNIQUE whole scheme lift. Zero/nonreduced tests included. -/
theorem identityKernel_unique_factor {T : Type u} [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))
    (hp : p ≫ L.identityPi D m = 1) :
    ∃! q : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityKernelObject D m,
      q ≫ L.identityKernelInclusion D m = p := by
  have hz := (L.identityKernel_point_iff D m p).mp hp
  have hf := (AugmentedIdempotentKernel.factor_iff (L.invariantComponentCounit D m)
    (L.identityComponentFunction D m) (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m) (L.residueComponentCoordinateMap D m)
    (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p)).mpr hz
  obtain ⟨φ,hφ,hu⟩ := AugmentedIdempotentKernel.unique_factor _ _
    (L.identityComponentFunction_counit D m) (L.identityComponentFunction_mul D m) _ _ hf
  let φ' : L.identityKernelRing D m →ₐ[κ] T := φ
  have hv : φ'.comp (L.identityKernelQuotient D m) =
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) p := hφ
  refine ⟨AffineEtaleReduction.affineMap φ', ?_, ?_⟩
  · exact (AffineEtaleReduction.affineMap_comp (L.identityKernelQuotient D m) φ').symm.trans
      ((congrArg AffineEtaleReduction.affineMap hv).trans
        (AffineEtaleReduction.affineMap_coordinates _ p))
  · intro q hq
    have hco : (AffineEtaleReduction.coordinates (L.identityKernelRing D m) q).comp
        (L.identityKernelQuotient D m) = AffineEtaleReduction.coordinates (L.componentResidueRing D m) p :=
      (ComponentAffine.coordinates_postcompose
        (show AffineEtaleReduction.affine (A := κ) T ⟶
          AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m) from q)
        (L.identityKernelQuotient D m)).symm.trans
          (congrArg (AffineEtaleReduction.coordinates (L.componentResidueRing D m)) hq)
    apply (AffineEtaleReduction.coordinatesEquiv (L.identityKernelRing D m)).injective
    exact (show AffineEtaleReduction.coordinates (L.identityKernelRing D m) q = φ' from hu _ hco).trans
      (AffineEtaleReduction.coordinates_affineMap (L.identityKernelRing D m) φ').symm

/-- The same quotient has its true localization structure at the identity idempotent. -/
theorem identityKernel_localization :
    IsLocalization.Away (L.identityResidueIdempotent D m) (L.identityKernelRing D m) :=
  AugmentedIdempotentKernel.localization _ _ (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m) _

/-- All scheme tests retain the exact whole identity coordinates of the target group. -/
theorem identityTargetCoordinates_one (X : Over (NaiveOrthogonal.Base (A := κ))) :
    NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X
      (1 : X ⟶ AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) =
      (Algebra.ofId κ (NaiveOrthogonal.globalRing X)).comp (L.invariantComponentCounit D m) := by
  letI : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
  letI := L.componentAlgebraPointGroup D m (NaiveOrthogonal.globalRing X)
  exact (L.componentSchemePointsMulEquiv D m X).map_one

/-- Every scheme test has a UNIQUE kernel lift. No assumption on its global section ring. -/
theorem identityKernel_allScheme_factor (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))
    (hp : p ≫ L.identityPi D m = 1) :
    ∃! q : X ⟶ L.identityKernelObject D m, q ≫ L.identityKernelInclusion D m = p := by
  let π : AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m) ⟶
      AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m) := L.identityPi D m
  have hp' : p ≫ π = 1 := hp
  let φ := NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p
  have hf : φ.comp (L.residueComponentCoordinateMap D m) =
      (Algebra.ofId κ (NaiveOrthogonal.globalRing X)).comp (L.invariantComponentCounit D m) := by
    have hv := congrArg (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X) hp'
    change NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X
      (p ≫ AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) = _ at hv
    rw [ComponentAffine.coordinates_spec_comp] at hv
    exact hv.trans (L.identityTargetCoordinates_one D m X)
  obtain ⟨ψ,hψ,hu⟩ := AugmentedIdempotentKernel.unique_factor _ _
    (L.identityComponentFunction_counit D m) (L.identityComponentFunction_mul D m) _ φ hf
  let q := (NaiveOrthogonal.affineOverHomEquiv (L.identityKernelRing D m) X).symm ψ
  have he : NaiveOrthogonal.affineOverHomEquiv (L.identityKernelRing D m) X q = ψ :=
    (NaiveOrthogonal.affineOverHomEquiv (L.identityKernelRing D m) X).apply_symm_apply ψ
  refine ⟨q, ?_, ?_⟩
  · apply (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X).injective
    change NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X
      (q ≫ AffineEtaleReduction.affineMap (L.identityKernelQuotient D m)) = φ
    rw [ComponentAffine.coordinates_spec_comp, he]
    exact hψ
  · intro q' hq'
    apply (NaiveOrthogonal.affineOverHomEquiv (L.identityKernelRing D m) X).injective
    rw [he]
    apply hu
    have hv := congrArg (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X) hq'
    change NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X
      (q' ≫ AffineEtaleReduction.affineMap (L.identityKernelQuotient D m)) = φ at hv
    exact (ComponentAffine.coordinates_spec_comp (L.componentResidueRing D m)
      (L.identityKernelRing D m) X
      (show X ⟶ AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m) from q')
      (L.identityKernelQuotient D m)).symm.trans hv

/-- The same whole coordinate kernel property on the ambient
object. This comparison only exposes the already proved scheme maps. -/
theorem scheme_identityKernel_allScheme_factor
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m)
    (hp : p ≫ L.identityPi D m = 1) :
    ∃! q : X ⟶ L.identityKernelObject D m,
      q ≫ L.identityKernelInclusion D m = p :=
  L.identityKernel_allScheme_factor D m X p hp

section Complete
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Terminal smoothness of the same entire identity-kernel quotient, without a kernel certificate. -/
theorem identityKernel_smooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth κ (L.identityKernelRing D m) := by
  letI := L.componentResidueRing_smooth D m hm
  exact AugmentedIdempotentKernel.smooth _ _ (L.identityComponentFunction_counit D m)
    (L.identityComponentFunction_mul D m) _
end Complete
end LocalDensityMass.BasedLattice
