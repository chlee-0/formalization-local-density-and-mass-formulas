import LocalDensityMass.Foundations.LatticeTheory.NormalGaInvariant
import LocalDensityMass.Foundations.Representations.RepresentationOrbit
import LocalDensityMass.Foundations.Representations.ClosedGaCharacter

/-! The normal invariant affine image has the given closed Ga
as its whole scheme-theoretic kernel. Orbit coefficients, reverse group map
and both inverse equations are constructed, without a kernel certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.ClosedGa
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [CharP κ 2]
local instance genericKernelGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa] [IsClosedImmersion jGa.left]
variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)), (GroupSchemeKernel.pointHom jGa X).range.Normal)

local instance orbitGGroup : GrpObj (G) := (inferInstance : GrpObj G)
local instance orbitNGroup : GrpObj (AdditiveGroupScheme.object κ) :=
  AdditiveGroupScheme.groupObject κ
local instance orbitInclusionHom : IsMonHom (jGa) :=
  (inferInstance : IsMonHom jGa)
local instance orbitCarrierFinite : Module.Finite κ (finiteCoordinateCarrier (jGa := jGa)) :=
  gaRepCarrierFinite (jGa := jGa)

local instance orbitTensorTargetGroup : GrpObj (Unitriangular.glObject κ
    (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) :=
  NaiveOrthogonal.groupObject 0
/-- Full chosen-vector fixedness in the exact generic orbit coordinates. -/
theorem orbit_fixed_input
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ AdditiveGroupScheme.object κ) :
    (RepresentationOrbit.arrays _
      (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
      (idealTensorSchemeRepresentation (jGa := jGa)) X
      (p ≫ jGa)).matrix.mulVec
        (PrimitiveLine.extend _ (alternatingLineCoordinates (jGa := jGa) κ)) =
      PrimitiveLine.extend _ (alternatingLineCoordinates (jGa := jGa) κ) := by
  rw [alternatingCoordinates_extend (jGa := jGa)]
  exact alternatingVector_fixed_allScheme (jGa := jGa) X p

/-- Coordinate-space orbit map of the same chosen alternating vector. -/
def alternatingOrbit : G ⟶
    AffineEtaleReduction.affine (A := κ) (MvPolynomial
      (Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) κ) :=
  RepresentationOrbit.morphism _
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
    (idealTensorSchemeRepresentation (jGa := jGa)) (alternatingLineCoordinates (jGa := jGa) κ)

theorem alternatingOrbit_invariant :
    RightInvariantAffine.action (jGa) ≫ alternatingOrbit (jGa := jGa) =
      CartesianMonoidalCategory.fst _ _ ≫ alternatingOrbit (jGa := jGa) :=
  RepresentationOrbit.right_invariant _ _ _ _ (jGa)
    (orbit_fixed_input (jGa := jGa))

/-- Whole coefficient preimages in given B, constructed internally. -/
def alternatingOrbitCoordinates : MvPolynomial
    (Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) κ →ₐ[κ]
      (RightInvariantAffine.invariants jGa) :=
  RightInvariantAffine.factorAlgebra _ (alternatingOrbit (jGa := jGa))
    (alternatingOrbit_invariant (jGa := jGa))

/-- The affine orbit factor through same Spec(B). -/
def alternatingOrbitFactor : (quotientObject jGa hN) ⟶
    AffineEtaleReduction.affine (A := κ) (MvPolynomial
      (Fin (Fintype.card (tensorIndex (jGa := jGa) (idealTensorDegree (jGa := jGa))))) κ) :=
  RightInvariantAffine.factor _ (alternatingOrbit (jGa := jGa))
    (alternatingOrbit_invariant (jGa := jGa))

theorem alternatingOrbitFactor_triangle :
    (projection jGa hN) ≫ alternatingOrbitFactor (jGa := jGa) (hN := hN) =
      alternatingOrbit (jGa := jGa) := RightInvariantAffine.factor_triangle _ _ _

/-- The entire coefficient algebra square is the invariant inclusion. -/
theorem alternatingOrbitCoordinates_entire :
    ((RightInvariantAffine.invariants jGa)).val.comp
      (alternatingOrbitCoordinates (jGa := jGa)) =
    NaiveOrthogonal.affineOverHomEquiv _ (G)
      (alternatingOrbit (jGa := jGa)) :=
  RightInvariantAffine.factorAlgebra_coordinates _ _ _

local instance orbitQGroup : GrpObj ((quotientObject jGa hN)) :=
  (quotientGroup jGa hN)
local instance orbitPiHom : IsMonHom ((projection jGa hN)) :=
  (projection_isMonHom jGa hN)
local instance orbitKernelGroup : GrpObj ((kernelObject jGa hN)) :=
  (kernelGroup jGa hN)
local instance schemeOrbitKernelGroup : GrpObj
    (GroupSchemeKernel.object ((projection jGa hN))) :=
  GroupSchemeKernel.groupObject ((projection jGa hN))
local instance orbitKernelInclusionHom : IsMonHom (GroupSchemeKernel.inclusion ((projection jGa hN))) :=
  GroupSchemeKernel.inclusion_isMonHom ((projection jGa hN))
local instance orbitKernelClosed : IsClosedImmersion (GroupSchemeKernel.inclusion ((projection jGa hN))).left :=
  GroupSchemeKernel.inclusion_closed ((projection jGa hN))
local instance orbitNClosed : IsClosedImmersion (jGa).left :=
  (inferInstance : IsClosedImmersion jGa.left)
local instance orbitNMono : Mono (jGa) := Over.mono_of_mono_left _
local instance orbitKernelMono : Mono (GroupSchemeKernel.inclusion ((projection jGa hN))) := Over.mono_of_mono_left _

/-- Every whole unit-fibre point fixes the same vector, including nonreduced tests. -/
theorem alternatingOrbit_kernel_fixed
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (hp : p ≫ (projection jGa hN) = 1) :
    (tensorPointArrays (jGa := jGa) (idealTensorDegree (jGa := jGa)) X p).matrix.mulVec
      (alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X)) =
      alternatingLineCoordinates (jGa := jGa) (NaiveOrthogonal.globalRing X) := by
  have hh := RepresentationOrbit.kernel_fixed _
    (tensorCoordinateBasis (jGa := jGa) (idealTensorDegree (jGa := jGa)))
    (idealTensorSchemeRepresentation (jGa := jGa)) (alternatingLineCoordinates (jGa := jGa) κ)
    (jGa) (orbit_fixed_input (jGa := jGa)) X p
    (by change p ≫ (projection jGa hN) =
      (1 : X ⟶ G) ≫ (projection jGa hN)
        rw [hp,MonObj.one_comp])
  rw [alternatingCoordinates_extend (jGa := jGa)] at hh
  exact hh

/-- Exact whole chosen Ga lifts for every point killed by pi. -/
theorem cokernelKernel_unique_Ga_lift
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (hp : p ≫ (projection jGa hN) = 1) :
    ∃! q : X ⟶ AdditiveGroupScheme.object κ,
      q ≫ jGa = p := by
  apply (alternatingLine_stabilizer_allScheme (jGa := jGa) X p).mp
  exact ⟨1,by rw [one_smul]; exact alternatingOrbit_kernel_fixed (jGa := jGa) (hN := hN) X p hp⟩

/-- Constructed reverse map from the entire kernel, without reduction. -/
def cokernelKernelToGa : (kernelObject jGa hN) ⟶
    AdditiveGroupScheme.object κ :=
  Classical.choose (cokernelKernel_unique_Ga_lift (jGa := jGa) (hN := hN) _
    (GroupSchemeKernel.inclusion ((projection jGa hN)))
    (GroupSchemeKernel.inclusion_identity ((projection jGa hN))))

theorem cokernelKernelToGa_triangle :
    cokernelKernelToGa (jGa := jGa) (hN := hN) ≫ jGa =
      GroupSchemeKernel.inclusion ((projection jGa hN)) :=
  (Classical.choose_spec (cokernelKernel_unique_Ga_lift (jGa := jGa) (hN := hN) _ _
    (GroupSchemeKernel.inclusion_identity ((projection jGa hN))))).1

theorem cokernelKernelToGa_isMonHom :
    IsMonHom (cokernelKernelToGa (jGa := jGa) (hN := hN)) :=
  GroupSchemeKernel.factor_isMonHom (jGa)
    (GroupSchemeKernel.inclusion ((projection jGa hN))) _
    (cokernelKernelToGa_triangle (jGa := jGa) (hN := hN))

/-- Same chosen Ga is isomorphic as a group to the whole central-Ga cokernel kernel. -/
def cokernelKernelIso : AdditiveGroupScheme.object κ ≅
    (kernelObject jGa hN) where
  hom := (toKernel jGa hN)
  inv := cokernelKernelToGa (jGa := jGa) (hN := hN)
  hom_inv_id := by
    apply (cancel_mono (jGa)).mp
    rw [Category.assoc,cokernelKernelToGa_triangle,
      (toKernel_triangle jGa hN),Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (GroupSchemeKernel.inclusion ((projection jGa hN)))).mp
    exact (Category.assoc (cokernelKernelToGa (jGa := jGa) (hN := hN))
      ((toKernel jGa hN))
      (GroupSchemeKernel.inclusion ((projection jGa hN)))).trans
      ((congrArg (fun z => cokernelKernelToGa (jGa := jGa) (hN := hN) ≫ z)
        ((toKernel_triangle jGa hN))).trans
        ((cokernelKernelToGa_triangle (jGa := jGa) (hN := hN)).trans
          (Category.id_comp _).symm))

/-- Both constructed isomorphism arrows retain their group laws. -/
theorem cokernelKernelIso_group :
    IsMonHom (cokernelKernelIso (jGa := jGa) (hN := hN)).hom ∧
      IsMonHom (cokernelKernelIso (jGa := jGa) (hN := hN)).inv :=
  ⟨(toKernel_isMonHom jGa hN),
    cokernelKernelToGa_isMonHom (jGa := jGa) (hN := hN)⟩

/-- All-scheme point group equivalence, given by postcomposition. -/
def cokernelKernelPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ AdditiveGroupScheme.object κ) ≃*
      (X ⟶ (kernelObject jGa hN)) := by
  let e := cokernelKernelIso (jGa := jGa) (hN := hN)
  letI : IsMonHom e.hom := (cokernelKernelIso_group (jGa := jGa) (hN := hN)).1
  exact {
    toFun := fun p => p ≫ e.hom
    invFun := fun p => p ≫ e.inv
    left_inv := fun p => by simp only [Category.assoc,e.hom_inv_id,Category.comp_id]
    right_inv := fun p => by simp only [Category.assoc,e.inv_hom_id,Category.comp_id]
    map_mul' := fun p q => MonObj.mul_comp p q e.hom }

/-- Whole point group comparison commutes with every scheme pullback. -/
theorem cokernelKernelPoints_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (p : Y ⟶ AdditiveGroupScheme.object κ) :
    cokernelKernelPointsMulEquiv (jGa := jGa) (hN := hN) X (f ≫ p) =
      f ≫ cokernelKernelPointsMulEquiv (jGa := jGa) (hN := hN) Y p := by
  change (f ≫ p) ≫ (cokernelKernelIso (jGa := jGa) (hN := hN)).hom =
    f ≫ p ≫ (cokernelKernelIso (jGa := jGa) (hN := hN)).hom
  exact Category.assoc _ _ _


end LocalDensityMass.ClosedGa
