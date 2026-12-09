import LocalDensityMass.Foundations.FlagVarieties.Families.FlagQuotientComparison
import LocalDensityMass.Geometry.Residual.QuotientReductivity

/-! The full ambient group and its reduced identity inclusion.
Scalar extension retains the entire base ring and all quotient triangles. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ClosureDomainExtension
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R]

/-- Closure-domain geometry extends to any closed receiving field,
without an algebraicity assumption on that receiving extension. -/
theorem domain (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    [IsDomain (AlgebraicClosure k ⊗[k] R)] : IsDomain (K ⊗[k] R) := by
  let e : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) K := e.toRingHom.toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) K := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let : IsDomain ((AlgebraicClosure k ⊗[k] R) ⊗[AlgebraicClosure k] K) := ClosedFieldTensor.domain
  let c := (Algebra.TensorProduct.comm (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] R) K).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange k (AlgebraicClosure k) K K R).toRingEquiv
  exact c.symm.toMulEquiv.isDomain _
end LocalDensityMass.ClosureDomainExtension

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
local notation "R0" => L.identityRightInvariantRing D m hm
local notation "E" => L.quotientFieldIncidenceGroup D m hm K
local notation "H" => L.quotientFieldAmbientConnectedObject D m hm K
local notation "h0" => L.quotientFieldAmbientConnectedInclusion D m hm K

/-- Same affine ring has its closure-domain structure internally. -/
theorem quotientFieldAmbientClosure_domain : IsDomain (AlgebraicClosure κ ⊗[κ] R0) := by
  let G := ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
    (L.identityRightInvariantObject D m hm))
  let : Smooth (L.identityRightInvariantObject D m hm).hom :=
    L.identityRightInvariantObject_smooth D m hm
  let : Smooth G.hom := by
    change Smooth (pullback.snd (L.identityRightInvariantObject D m hm).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)))
    infer_instance
  let : IsReduced G.left := AffineReducedField.smooth_reduced G
  let : IsNoetherian G.left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (CommRingCat.of (AlgebraicClosure κ))) G.hom inferInstance inferInstance) }
  let : ConnectedSpace G.left := L.identityRightInvariant_geometric_fibre_connected D m hm
  let : IrreducibleSpace G.left := ConnectedGroupIrreducible.irreducible G
  let : IsIntegral G.left := isIntegral_of_irreducibleSpace_of_isReduced _
  let c := (Over.forget _).mapIso (LeftTensorGroup.iso (k := κ) R0 (AlgebraicClosure κ))
  let : IsIso c.hom := c.isIso_hom
  let : IsIntegral (GroupFiberNeighborhood.fiberObject (A := κ) R0 (AlgebraicClosure κ)).left := by
    change IsIntegral G.left
    infer_instance
  let : IsIntegral (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] R0)).left :=
    @IsIntegral.of_isIso _ _ (show IsIntegral G.left from inferInstance) c.hom c.isIso_hom
  exact (affine_isIntegral_iff (CommRingCat.of (AlgebraicClosure κ ⊗[κ] R0))).mp
    (@IsIntegral.of_isIso _ _ (show IsIntegral G.left from inferInstance) c.hom c.isIso_hom)

/-- Entire full E is integral at every receiving closed field. -/
theorem quotientFieldAmbient_integral : IsIntegral (E).left := by
  let := L.quotientFieldAmbientClosure_domain D m hm
  let : Algebra.FiniteType κ R0 := by
    have ht : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap κ R0))) :=
      (L.identityRightInvariantObject_geometry D m hm).2
    exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp ht)
  let : IsDomain (K ⊗[κ] R0) := ClosureDomainExtension.domain R0 K
  let c := (Over.forget _).mapIso (LeftTensorGroup.iso (k := κ) R0 K)
  let : IsIso c.hom := c.isIso_hom
  let : IsIso c.inv := c.isIso_inv
  exact @IsIntegral.of_isIso _ _
    ((affine_isIntegral_iff (CommRingCat.of (K ⊗[κ] R0))).mpr inferInstance) c.inv c.isIso_inv

/-- The full E is connected, including transcendental receiving extensions. -/
theorem quotientFieldAmbient_connected : ConnectedSpace (E).left := by
  let := L.quotientFieldAmbient_integral D m hm K
  infer_instance

/-- Its reduced identity inclusion is a whole Scheme Iso.
Reduction is used only for this integral ambient source. -/
def quotientFieldAmbientConnectedIso : H ≅ E := by
  let := L.quotientFieldAmbient_integral D m hm K
  let := L.quotientFieldAmbient_connected D m hm K
  let : Mono h0 := SolvableConnectedComponent.inclusion_mono E
  let r : E ⟶ H := ReducedIdentityFactor.factor E (𝟙 E)
  have hr : r ≫ h0 = 𝟙 E := ReducedIdentityFactor.factor_triangle E (𝟙 E)
  exact ⟨h0,r,by apply (cancel_mono h0).mp; simp only [Category.assoc,hr,Category.comp_id,Category.id_comp],hr⟩

/-- Both group-map directions retain the same ambient inclusion. -/
theorem quotientFieldAmbientConnectedIso_group :
    IsMonHom (L.quotientFieldAmbientConnectedIso D m hm K).hom ∧
    IsMonHom (L.quotientFieldAmbientConnectedIso D m hm K).inv := by
  let : Mono h0 := SolvableConnectedComponent.inclusion_mono E
  refine ⟨L.quotientFieldAmbientConnectedInclusion_group D m hm K,?_⟩
  exact GroupSchemeKernel.factor_isMonHom h0 (𝟙 E) _
    (L.quotientFieldAmbientConnectedIso D m hm K).inv_hom_id

/-- Both ambient inverse laws on every Scheme test, including empty and nonreduced tests. -/
theorem quotientFieldAmbientConnectedIso_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ E) (y : T ⟶ H) :
    (x ≫ (L.quotientFieldAmbientConnectedIso D m hm K).inv) ≫ h0 = x ∧
    (y ≫ h0) ≫ (L.quotientFieldAmbientConnectedIso D m hm K).inv = y :=
  ⟨by change (x ≫ (L.quotientFieldAmbientConnectedIso D m hm K).inv) ≫
      (L.quotientFieldAmbientConnectedIso D m hm K).hom = x
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id],
    by change (y ≫ (L.quotientFieldAmbientConnectedIso D m hm K).hom) ≫
      (L.quotientFieldAmbientConnectedIso D m hm K).inv = y
       simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]⟩

local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local notation "hs0" => L.quotientFieldBorelFlag_ordered D m hm K
local notation "Z0" => L.quotientFieldFiniteFlagSpace D m hm K s0
local notation "Q0" => L.quotientFieldBorelOrbitGluedOver D m hm K
local notation "p0" => L.quotientFieldBorelOrbitGlobalMapOver D m hm K
local notation "o0" => L.quotientFieldFiniteFlagOrbitMap D m hm K s0 hs0 false
variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))
include bs0
local notation "q0" => L.quotientFieldFlagBaseClass D m hm K s0 bs0 hs0
local notation "O0" => L.quotientFieldFlagOrbitScheme D m hm K s0 bs0 q0
local notation "pi0" => L.quotientFieldFlagOrbitProjection D m hm K s0 bs0 q0
local notation "i0" => L.quotientFieldFlagOrbitSchemeInclusion D m hm K s0 bs0 q0
local notation "f0" => L.quotientFieldBorelQuotientFlagMap D m hm K bs0
local notation "r0" => L.quotientFieldBorelOrbitToQuotient D m hm K bs0

/-- The full E orbit map factors whole through the same chosen H orbit. -/
theorem quotientFieldFullOrbit_triangle :
    ((L.quotientFieldAmbientConnectedIso D m hm K).inv ≫ pi0) ≫ i0 = o0 := by
  rw [Category.assoc,L.quotientFieldFlagOrbitProjection_inclusion,
    L.quotientFieldFlagBaseClass_orbit,← Category.assoc]
  change ((L.quotientFieldAmbientConnectedIso D m hm K).inv ≫
    (L.quotientFieldAmbientConnectedIso D m hm K).hom) ≫ o0 = o0
  rw [Iso.inv_hom_id,Category.id_comp]

/-- Quotient descent constructs its unique regular map into same closed O0. -/
theorem quotientFieldBorelQuotientToOrbit_exists_unique :
    ∃! g : Q0 ⟶ O0, p0 ≫ g = (L.quotientFieldAmbientConnectedIso D m hm K).inv ≫ pi0 := by
  apply L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K
  let := L.quotientFieldFlagOrbitScheme_immersion D m hm K s0 bs0 q0
  let : Mono i0 := Over.mono_of_mono_left _
  apply (cancel_mono i0).mp
  simp only [Category.assoc,L.quotientFieldFullOrbit_triangle]
  exact L.quotientFieldBorelFlagOrbit_right_invariant D m hm K bs0

/-- Inverse receiver map on the entire glued quotient. -/
def quotientFieldBorelQuotientToOrbit : Q0 ⟶ O0 :=
  (L.quotientFieldBorelQuotientToOrbit_exists_unique D m hm K bs0).choose

/-- The full E quotient projection and the H projection stay literal. -/
theorem quotientFieldBorelQuotientToOrbit_triangle :
    p0 ≫ L.quotientFieldBorelQuotientToOrbit D m hm K bs0 =
      (L.quotientFieldAmbientConnectedIso D m hm K).inv ≫ pi0 :=
  (L.quotientFieldBorelQuotientToOrbit_exists_unique D m hm K bs0).choose_spec.1

/-- Whole comparison with the existing quotient-to-flag map. -/
theorem quotientFieldBorelQuotientToOrbit_flag_triangle :
    L.quotientFieldBorelQuotientToOrbit D m hm K bs0 ≫ i0 = f0 := by
  let := L.quotientFieldBorelOrbitGlobalMap_isRegularEpi D m hm K
  apply (cancel_epi p0).mp
  rw [← Category.assoc,L.quotientFieldBorelQuotientToOrbit_triangle,
    L.quotientFieldFullOrbit_triangle,L.quotientFieldBorelQuotientFlagMap_triangle]

/-- Entire E/B quotient, with its object and projection, is same closed orbit. -/
def quotientFieldBorelQuotientOrbitIso : Q0 ≅ O0 where
  hom := L.quotientFieldBorelQuotientToOrbit D m hm K bs0
  inv := r0
  hom_inv_id := by
    let : Mono f0 := L.quotientFieldBorelQuotientFlagMap_mono D m hm K bs0
    apply (cancel_mono f0).mp
    rw [Category.assoc,L.quotientFieldBorelOrbitToQuotient_flag_triangle,
      L.quotientFieldBorelQuotientToOrbit_flag_triangle,Category.id_comp]
  inv_hom_id := by
    let := L.quotientFieldFlagOrbitScheme_immersion D m hm K s0 bs0 q0
    let : Mono i0 := Over.mono_of_mono_left _
    apply (cancel_mono i0).mp
    rw [Category.assoc,L.quotientFieldBorelQuotientToOrbit_flag_triangle,
      L.quotientFieldBorelOrbitToQuotient_flag_triangle,Category.id_comp]

/-- Both quotient/projections and both Z triangles of the whole Iso. -/
theorem quotientFieldBorelQuotientOrbitIso_triangles :
    p0 ≫ (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).hom =
      (L.quotientFieldAmbientConnectedIso D m hm K).inv ≫ pi0 ∧
    pi0 ≫ (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).inv = h0 ≫ p0 ∧
    (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).hom ≫ i0 = f0 ∧
    (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).inv ≫ f0 = i0 :=
  ⟨L.quotientFieldBorelQuotientToOrbit_triangle D m hm K bs0,
    L.quotientFieldBorelOrbitToQuotient_triangle D m hm K bs0,
    L.quotientFieldBorelQuotientToOrbit_flag_triangle D m hm K bs0,
    L.quotientFieldBorelOrbitToQuotient_flag_triangle D m hm K bs0⟩

/-- The entire chosen quotient is proper; closedness/properness are supplied internally. -/
theorem quotientFieldBorelQuotient_proper : IsProper (Q0).hom := by
  let := L.quotientFieldBorelChosenOrbit_proper D m hm K bs0
  let c := L.quotientFieldBorelQuotientOrbitIso D m hm K bs0
  have hp : IsProper (c.hom.left ≫ (O0).hom) := inferInstance
  rw [c.hom.w] at hp
  exact hp

/-- The comparison map is now a closed immersion, retaining its entire kernel. -/
theorem quotientFieldBorelQuotientFlagMap_closed : IsClosedImmersion (f0).left := by
  let c := L.quotientFieldBorelQuotientOrbitIso D m hm K bs0
  let := L.quotientFieldFlagOrbitScheme_closed D m hm K s0 bs0 q0
    (L.quotientFieldBorelFlag_bound_and_closed D m hm K bs0).2
  have hh : IsClosedImmersion (c.hom.left ≫ (i0).left) := inferInstance
  change IsClosedImmersion (L.quotientFieldBorelQuotientToOrbit D m hm K bs0 ≫ i0).left at hh
  rw [L.quotientFieldBorelQuotientToOrbit_flag_triangle] at hh
  exact hh

/-- Both inverse laws on every Scheme test of the entire quotient. -/
theorem quotientFieldBorelQuotientOrbitIso_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ Q0) (y : T ⟶ O0) :
    (x ≫ (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).hom) ≫
      (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).inv = x ∧
    (y ≫ (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).inv) ≫
      (L.quotientFieldBorelQuotientOrbitIso D m hm K bs0).hom = y :=
  ⟨by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id],
    by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

end LocalDensityMass.BasedLattice
