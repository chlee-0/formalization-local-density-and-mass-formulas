import LocalDensityMass.Foundations.GroupSchemes.PowerMapDominance
import LocalDensityMass.Foundations.GroupSchemes.ConnectedGroupIrreducible

/-! Same finite FF q transfers H0 power dominance to integral Q.
A uniform power of every geometric Q point has odd order. H0 power
dominance remains an explicit open obligation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance powerQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance powerHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance powerNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance powerFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance powerFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance powerFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj
local instance powerqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance powerFieldqHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance
local instance powerQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance powerQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance powerQSmooth : Smooth (L.identityRightInvariantObject D m hm).hom := L.identityRightInvariantObject_smooth D m hm
local instance powerFieldQFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).2
local instance powerFieldQAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).1
local instance powerFieldQSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom :=
  by
    change Smooth (pullback.snd (L.identityRightInvariantObject D m hm).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)))
    infer_instance
local instance powerFieldQReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := AffineReducedField.smooth_reduced _
local instance powerFieldQNoetherian : IsNoetherian ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left :=
  { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of (AlgebraicClosure κ))) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom inferInstance inferInstance) }


/-- Every true geometric Q point has finite order, by proper scalar
point equivalences and finite-type coefficient fields. -/
theorem quotientGeometricPoint_isOfFinOrder
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) : IsOfFinOrder x := by
  let G := L.identityRightInvariantObject D m hm
  let d := GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)
  let e := (ScalarFiber.preIsoPoints ((Over.pullback d).obj G)
    (ComponentAffine.sameFieldTestIso (k := AlgebraicClosure κ)).symm).trans (ScalarFiber.pointsMulEquiv d G)
  have hx := AffineFiniteFieldPoints.isOfFinOrder G (e x)
  have h := e.symm.toMonoidHom.isOfFinOrder hx
  simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using h

/-- Same Q constructs one uniform two-power whose values all have odd order.
The exponent and representation are internal, including the zero carrier. -/
theorem quotientGeometric_uniform_odd_power :
    ∃ r : ℕ, ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), Odd (orderOf (x^(2^r))) := by
  obtain ⟨s,ρ,hρ,_⟩ := L.quotientFieldKernel_faithful_eigenbasis_criterion D m hm (AlgebraicClosure κ)
  refine ⟨s,?_⟩
  intro x
  simpa only [Module.finrank_fin_fun] using UniformOddPower.point_power_odd ρ hρ x (L.quotientGeometricPoint_isOfFinOrder D m hm x)

local instance powerFieldQIntegral : IsIntegral ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := L.identityRightInvariant_geometric_integral D m hm
local instance powerHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance powerHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance powerHSmooth : Smooth (L.residualIdentityObject D).hom := L.residualIdentity_smooth D
local instance powerFieldHAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).1
local instance powerFieldHSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).hom := by
  change Smooth (pullback.snd (L.residualIdentityObject D).hom
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)))
  infer_instance
local instance powerFieldHReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left := AffineReducedField.smooth_reduced _
local instance powerFieldqFinite : IsFinite ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)).left := (L.residualQuotient_field_finite_coordinates D m hm (AlgebraicClosure κ)).1
local instance powerFieldqSurjective : Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)).left := MorphismProperty.overPullbackMap (P := @Surjective) _ _ (L.identityRightInvariantResidualIdentityFactor_surjective D m hm)

/-- Same finite FF q and integral Q transfer target
power dominance for every exponent. Target dominance remains explicit. -/
theorem quotientGeometric_power_dominant (r : ℕ)
    (hd : IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^r).left) :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)))^r).left :=
  PowerMapDominance.dominant_of_finite ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)) r hd

/-- Uniform power, finite q, flat opens and whole closed-field
point lifts construct the odd-order open IF H0's power is dominant.
Neither this target dominance nor source semisimplicity is asserted. -/
theorem quotientGeometric_odd_open_of_target_power :
    ∃ r : ℕ,
      IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^(2^r)).left →
      ∃ O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left,
        IsOpen O ∧ O.Nonempty ∧ ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → Odd (orderOf x) := by
  obtain ⟨r,hr⟩ := L.quotientGeometric_uniform_odd_power D m hm
  refine ⟨r,?_⟩
  intro hd
  let f := (𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)))^(2^r)
  letI : IsDominant f.left := L.quotientGeometric_power_dominant D m hm (2^r) hd
  obtain ⟨O,hO,hne,hsub⟩ := PowerMapDominance.nonempty_open_image f
  refine ⟨O,hO,hne,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := PowerMapDominance.point_lift_of_image f x (hsub hx)
  have he : a^(2^r) = x := (PowerMapDominance.point_power _ _ a).symm.trans ha
  rw [← he]
  exact hr a

/-- Whole reduced subgroup and every scheme test are killed under only the
H0 power-dominance premise. All prior source geometry is internal;
that classical-target premise remains unproved, with the whole K retained. -/
theorem quotientGeometricReducedKernel_target_power_criterion :
    ∃ r : ℕ,
      IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^(2^r)).left →
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)), p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1) ∧
      Nonempty ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))) := by
  obtain ⟨r,hr⟩ := L.quotientGeometric_odd_open_of_target_power D m hm
  refine ⟨r,?_⟩
  intro hd
  obtain ⟨O,hO,hne,hodd⟩ := hr hd
  exact ⟨L.quotientGeometricReducedKernel_eq_one_of_open_orders D m hm O hO hne hodd,
    L.quotientGeometricReducedKernel_allScheme_of_open_orders D m hm O hO hne hodd,
    ⟨L.quotientGeometricReducedKernelUnitIsoOfOpenOrders D m hm O hO hne hodd⟩⟩

/-- Fixed concrete target frontier: dominance of H0's SQUARE map
suffices for the entire true reduced q-kernel and every scheme test. That
dominance remains explicit. No centre/torus/semisimplicity certificate. -/
theorem quotientGeometricReducedKernel_eq_one_of_target_square
    (hd : IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left) :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)), p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1) ∧
    Nonempty ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))) := by
  obtain ⟨r,hr⟩ := L.quotientGeometricReducedKernel_target_power_criterion D m hm
  exact hr (PowerMapDominance.two_power_dominant hd r)
end LocalDensityMass.BasedLattice
