import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityLineCharacter
import LocalDensityMass.Foundations.Representations.RepresentationOrbit
import LocalDensityMass.Geometry.Kernel.Quotients.KernelInvariantFibreStabilization

/-! Same-B orbit coefficients and the whole invariant
projection kernel isomorphism with U0, including all scheme tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] invariantDeltaRing invariantDeltaAlgebra
  invariantDeltaAddCommMonoid invariantDeltaModule
local instance kernelIdentityOrbitGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelIdentityOrbitNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance kernelIdentityOrbitInclusionHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance kernelIdentityOrbitCarrierFinite : Module.Finite κ (L.u0FiniteCoordinateCarrier D m hm) :=
  L.repCarrierFinite D m hm

local instance kernelIdentityOrbitTensorTargetGroup : GrpObj (Unitriangular.glObject κ
    (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) :=
  NaiveOrthogonal.groupObject 0
/-- Full chosen-vector fixedness in the exact generic orbit coordinates. -/
theorem u0Orbit_fixed_input
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.reducedKernelIdentityObject D m hm) :
    (RepresentationOrbit.arrays _
      (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
      (L.u0IdealTensorSchemeRepresentation D m hm) X
      (p ≫ L.reducedKernelIdentityToIdentity D m hm)).matrix.mulVec
        (PrimitiveLine.extend _ (L.u0AlternatingLineCoordinates D m hm κ)) =
      PrimitiveLine.extend _ (L.u0AlternatingLineCoordinates D m hm κ) := by
  rw [L.u0AlternatingCoordinates_extend D m hm]
  exact L.u0AlternatingVector_fixed_allScheme D m hm X p

/-- Coordinate-space orbit map of the same chosen alternating vector. -/
def u0AlternatingOrbit : L.identityKernelObject D m ⟶
    AffineEtaleReduction.affine (A := κ) (MvPolynomial
      (Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) κ) :=
  RepresentationOrbit.morphism _
    (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
    (L.u0IdealTensorSchemeRepresentation D m hm) (L.u0AlternatingLineCoordinates D m hm κ)

theorem u0AlternatingOrbit_invariant :
    L.identityRightAction D m hm ≫ L.u0AlternatingOrbit D m hm =
      CartesianMonoidalCategory.fst _ _ ≫ L.u0AlternatingOrbit D m hm :=
  RepresentationOrbit.right_invariant _ _ _ _ (L.reducedKernelIdentityToIdentity D m hm)
    (L.u0Orbit_fixed_input D m hm)

/-- Whole coefficient preimages in same B, constructed internally. -/
def u0AlternatingOrbitCoordinates : MvPolynomial
    (Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) κ →ₐ[κ]
      L.identityRightInvariantRing D m hm :=
  RightInvariantAffine.factorAlgebra _ (L.u0AlternatingOrbit D m hm)
    (L.u0AlternatingOrbit_invariant D m hm)

/-- The affine orbit factor through same Spec(B). -/
def u0AlternatingOrbitFactor : L.identityRightInvariantObject D m hm ⟶
    AffineEtaleReduction.affine (A := κ) (MvPolynomial
      (Fin (Fintype.card (L.u0TensorIndex D m hm (L.u0IdealTensorDegree D m hm)))) κ) :=
  RightInvariantAffine.factor _ (L.u0AlternatingOrbit D m hm)
    (L.u0AlternatingOrbit_invariant D m hm)

theorem u0AlternatingOrbitFactor_triangle :
    L.identityRightInvariantProjection D m hm ≫ L.u0AlternatingOrbitFactor D m hm =
      L.u0AlternatingOrbit D m hm := RightInvariantAffine.factor_triangle _ _ _

/-- The entire coefficient algebra square is the invariant inclusion. -/
theorem u0AlternatingOrbitCoordinates_entire :
    (L.identityRightInvariantRing D m hm).val.comp
      (L.u0AlternatingOrbitCoordinates D m hm) =
    NaiveOrthogonal.affineOverHomEquiv _ (L.identityKernelObject D m)
      (L.u0AlternatingOrbit D m hm) :=
  RightInvariantAffine.factorAlgebra_coordinates _ _ _

local instance kernelIdentityOrbitQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance kernelIdentityOrbitQAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityRightInvariantRing D m hm)) := L.identityRightInvariantGroup D m hm
local instance kernelIdentityOrbitPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm
local instance kernelIdentityOrbitKernelGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  L.identityRightInvariantKernelGroup D m hm
local instance kernelIdentityOrbitKernelInclusionHom : IsMonHom (L.identityRightInvariantKernelInclusion D m hm) :=
  L.identityRightInvariantKernelInclusion_isMonHom D m hm
local instance kernelIdentityOrbitKernelClosed : IsClosedImmersion (L.identityRightInvariantKernelInclusion D m hm).left :=
  L.identityRightInvariantKernelInclusion_closed D m hm
local instance kernelIdentityOrbitNClosed : IsClosedImmersion (L.reducedKernelIdentityToIdentity D m hm).left :=
  L.reducedKernelIdentityToIdentity_closed D m hm
local instance kernelIdentityOrbitNMono : Mono (L.reducedKernelIdentityToIdentity D m hm) := Over.mono_of_mono_left _
local instance kernelIdentityOrbitKernelMono : Mono (L.identityRightInvariantKernelInclusion D m hm) := Over.mono_of_mono_left _

/-- Every whole unit-fibre point fixes the same vector, including nonreduced tests. -/
theorem u0AlternatingOrbit_kernel_fixed
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m)
    (hp : p ≫ L.identityRightInvariantProjection D m hm = 1) :
    (L.u0TensorPointArrays D m hm (L.u0IdealTensorDegree D m hm) X p).matrix.mulVec
      (L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X)) =
      L.u0AlternatingLineCoordinates D m hm (NaiveOrthogonal.globalRing X) := by
  have hh := RepresentationOrbit.kernel_fixed _
    (L.u0TensorCoordinateBasis D m hm (L.u0IdealTensorDegree D m hm))
    (L.u0IdealTensorSchemeRepresentation D m hm) (L.u0AlternatingLineCoordinates D m hm κ)
    (L.reducedKernelIdentityToIdentity D m hm) (L.u0Orbit_fixed_input D m hm) X p
    (by change p ≫ L.identityRightInvariantProjection D m hm =
      (1 : X ⟶ L.identityKernelObject D m) ≫ L.identityRightInvariantProjection D m hm
        rw [hp,MonObj.one_comp])
  rw [L.u0AlternatingCoordinates_extend D m hm] at hh
  exact hh

/-- Exact whole U0 lifts for every point killed by pi. -/
theorem identityRightInvariantKernel_unique_u0_lift
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m)
    (hp : p ≫ L.identityRightInvariantProjection D m hm = 1) :
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p := by
  apply (L.u0AlternatingLine_stabilizer_allScheme D m hm X p).mp
  exact ⟨1,by rw [one_smul]; exact L.u0AlternatingOrbit_kernel_fixed D m hm X p hp⟩

/-- Constructed reverse map from the entire kernel, without reduction. -/
def identityRightInvariantKernelToU0 : L.identityRightInvariantKernelObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  Classical.choose (L.identityRightInvariantKernel_unique_u0_lift D m hm _
    (L.identityRightInvariantKernelInclusion D m hm)
    (L.identityRightInvariantKernelInclusion_identity D m hm))

theorem identityRightInvariantKernelToU0_triangle :
    L.identityRightInvariantKernelToU0 D m hm ≫ L.reducedKernelIdentityToIdentity D m hm =
      L.identityRightInvariantKernelInclusion D m hm :=
  (Classical.choose_spec (L.identityRightInvariantKernel_unique_u0_lift D m hm _ _
    (L.identityRightInvariantKernelInclusion_identity D m hm))).1

theorem identityRightInvariantKernelToU0_isMonHom :
    IsMonHom (L.identityRightInvariantKernelToU0 D m hm) :=
  GroupSchemeKernel.factor_isMonHom (L.reducedKernelIdentityToIdentity D m hm)
    (L.identityRightInvariantKernelInclusion D m hm) _
    (L.identityRightInvariantKernelToU0_triangle D m hm)

/-- Same U0 is isomorphic as a group to the whole pi kernel. -/
def u0InvariantKernelIso : L.reducedKernelIdentityObject D m hm ≅
    L.identityRightInvariantKernelObject D m hm where
  hom := L.reducedKernelIdentityToInvariantKernel D m hm
  inv := L.identityRightInvariantKernelToU0 D m hm
  hom_inv_id := by
    apply (cancel_mono (L.reducedKernelIdentityToIdentity D m hm)).mp
    rw [Category.assoc,L.identityRightInvariantKernelToU0_triangle,
      L.reducedKernelIdentityToInvariantKernel_triangle,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (L.identityRightInvariantKernelInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityToInvariantKernel_triangle,
      L.identityRightInvariantKernelToU0_triangle,Category.id_comp]

/-- Both constructed isomorphism arrows retain their group laws. -/
theorem u0InvariantKernelIso_group :
    IsMonHom (L.u0InvariantKernelIso D m hm).hom ∧
      IsMonHom (L.u0InvariantKernelIso D m hm).inv :=
  ⟨L.reducedKernelIdentityToInvariantKernel_isMonHom D m hm,
    L.identityRightInvariantKernelToU0_isMonHom D m hm⟩

/-- All-scheme point group equivalence, given by postcomposition. -/
def u0InvariantKernelPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelIdentityObject D m hm) ≃*
      (X ⟶ L.identityRightInvariantKernelObject D m hm) := by
  let e := L.u0InvariantKernelIso D m hm
  letI : IsMonHom e.hom := (L.u0InvariantKernelIso_group D m hm).1
  exact {
    toFun := fun p => p ≫ e.hom
    invFun := fun p => p ≫ e.inv
    left_inv := fun p => by simp only [Category.assoc,e.hom_inv_id,Category.comp_id]
    right_inv := fun p => by simp only [Category.assoc,e.inv_hom_id,Category.comp_id]
    map_mul' := fun p q => MonObj.mul_comp p q e.hom }

/-- Whole point group comparison commutes with every scheme pullback. -/
theorem u0InvariantKernelPoints_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (p : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    L.u0InvariantKernelPointsMulEquiv D m hm X (f ≫ p) =
      f ≫ L.u0InvariantKernelPointsMulEquiv D m hm Y p := by
  change (f ≫ p) ≫ (L.u0InvariantKernelIso D m hm).hom =
    f ≫ p ≫ (L.u0InvariantKernelIso D m hm).hom
  exact Category.assoc _ _ _

local instance orbitGAffine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance orbitNAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Equality of the entire augmentation fibre ideal and closed U0 ideal. -/
theorem identityRightInvariantFibreIdeal_eq_u0 :
    L.identityRightInvariantFibreIdeal D m hm = L.u0DefiningIdeal D m hm := by
  let f : L.identityKernelObject D m ⟶
      AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm) :=
    L.identityRightInvariantProjection D m hm
  have hf : AffineAugmentationKernel.ideal (k := κ) (B := L.identityRightInvariantRing D m hm) f = L.identityRightInvariantFibreIdeal D m hm :=
    L.identityRightInvariantKernel_coordinateIdeal D m hm
  apply le_antisymm
  · have he := (AffineAugmentationKernel.point_iff (k := κ) (B := L.identityRightInvariantRing D m hm) f _
      (L.reducedKernelIdentityToIdentity D m hm)).mpr
      (by
        exact (L.identityRightInvariantProjection_subgroup_unit D m hm).trans
          (MonObj.one_comp (L.identityRightInvariantProjection D m hm)))
    rw [NaiveOrthogonal.affineOverHomEquiv_comp,AffineGlobalCoordinates.globalIso_coordinates,
      AlgHom.comp_id,hf] at he
    exact he
  · let X := AffineAugmentationKernel.object (k := κ) (B := L.identityRightInvariantRing D m hm) f
    let p := AffineAugmentationKernel.inclusion (k := κ) (B := L.identityRightInvariantRing D m hm) f
    obtain ⟨q,hq,_⟩ := L.identityRightInvariantKernel_unique_u0_lift D m hm X p
      (AffineAugmentationKernel.inclusion_identity (k := κ) (B := L.identityRightInvariantRing D m hm) f)
    have he := (AffineClosedSubgroupCoordinates.point_factor_iff
      (L.reducedKernelIdentityToIdentity D m hm) X p).mpr
      ⟨q,hq,fun y hy => (cancel_mono _).mp (hy.trans hq.symm)⟩
    simp only [p,AffineAugmentationKernel.inclusion,Category.assoc,Iso.inv_hom_id,
      Category.comp_id] at he
    have hc := SmoothSchemeCenterFactorization.coordinates_postcompose _ X
      (AffineAugmentationKernel.quotient (k := κ) (B := L.identityRightInvariantRing D m hm) f) (𝟙 X)
    have hid := congrArg (NaiveOrthogonal.affineOverHomEquiv
      (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) X)
      (Category.id_comp (AffineEtaleReduction.affineMap
        (AffineAugmentationKernel.quotient (k := κ) (B := L.identityRightInvariantRing D m hm) f)))
    have hc' := hid.symm.trans hc
    let e := ComponentAffine.globalIso (L.identityKernelObject D m)
    let a := AffineEtaleReduction.affineMap
      (AffineAugmentationKernel.quotient (k := κ) (B := L.identityRightInvariantRing D m hm) f)
    have hcomp : (a ≫ e.inv) ≫ e.hom = a :=
      (Category.assoc a e.inv e.hom).trans
        ((congrArg (fun z => a ≫ z) e.inv_hom_id).trans (Category.comp_id a))
    have hcoords := congrArg (NaiveOrthogonal.affineOverHomEquiv
      (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) X) hcomp
    have he' := he.trans_eq (congrArg
      (fun φ : NaiveOrthogonal.globalRing (L.identityKernelObject D m) →ₐ[κ]
        NaiveOrthogonal.globalRing X => RingHom.ker φ.toRingHom) (hcoords.trans hc'))
    intro a ha
    have hz := he' ha
    change (NaiveOrthogonal.affineOverHomEquiv (AffineAugmentationKernel.Ring (k := κ) (B := L.identityRightInvariantRing D m hm) f) X (𝟙 X))
      ((AffineAugmentationKernel.quotient (k := κ) (B := L.identityRightInvariantRing D m hm) f) a) = 0 at hz
    have hi : Function.Injective
        (NaiveOrthogonal.affineOverHomEquiv (AffineAugmentationKernel.Ring (k := κ) (B := L.identityRightInvariantRing D m hm) f) X (𝟙 X)) :=
      (NaiveOrthogonal.affineGlobalEquiv (AffineAugmentationKernel.Ring (k := κ) (B := L.identityRightInvariantRing D m hm) f)).symm.injective
    have hz' : (AffineAugmentationKernel.quotient (k := κ) (B := L.identityRightInvariantRing D m hm) f) a = 0 := hi (hz.trans (map_zero _).symm)
    rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz'

end LocalDensityMass.BasedLattice
