import LocalDensityMass.Geometry.Residual.ResidualTargetGeometryBasic

/-! Nonempty integral affine target opens for the generic-freeness step.
The entire preimage remains the map. No flat-open witness is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.IntegralAffineTarget

/-- Remove other irreducible components, then refine by an affine open. -/
theorem exists_integral (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] [Nonempty X] :
    ∃ V : X.affineOpens, (V.1 : Set X).Nonempty ∧ IsIntegral V.1.toScheme := by
  let x : X := Classical.arbitrary X
  let U : X.Opens :=
    ⟨(⋃₀ (irreducibleComponents X \ {irreducibleComponent x}))ᶜ, by
      rw [Set.sUnion_eq_biUnion,isOpen_compl_iff]
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.diff.isClosed_biUnion
        fun W hW => isClosed_of_mem_irreducibleComponents W hW.1⟩
  have hU : closure U = irreducibleComponent x :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents _
      (irreducibleComponent_mem_irreducibleComponents x)
  letI : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp
    (isIrreducible_iff_closure.mp (hU ▸ isIrreducible_irreducibleComponent))
  letI : IsIntegral U := isIntegral_of_irreducibleSpace_of_isReduced _
  let u : U := Classical.arbitrary U
  obtain ⟨_,⟨V,hV,rfl⟩,hu,hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open u.property U.isOpen
  have hr : Set.range (Scheme.Opens.ι V) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι V,U.range_ι]
    exact hVU
  let j := IsOpenImmersion.lift U.ι (Scheme.Opens.ι V) hr
  haveI : IsOpenImmersion (j ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  letI : IsOpenImmersion j := IsOpenImmersion.of_comp j U.ι
  letI : Nonempty (Scheme.Opens.toScheme V) := ⟨⟨u.val,hu⟩⟩
  exact ⟨⟨V,hV⟩,⟨u.val,hu⟩,isIntegral_of_isOpenImmersion j⟩

/-- The chart has its Noetherian domain, with no supplied domain certificate. -/
theorem exists_domain (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] [Nonempty X] :
    ∃ V : X.affineOpens, (V.1 : Set X).Nonempty ∧ IsIntegral V.1.toScheme ∧
      IsDomain Γ(X,V.1) ∧ IsNoetherianRing Γ(X,V.1) := by
  obtain ⟨V,hV,hI⟩ := exists_integral X
  letI := hI
  have hD : IsDomain Γ(X,V.1) := by
    exact V.1.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact ⟨V,hV,hI,hD,IsLocallyNoetherian.component_noetherian V⟩
end LocalDensityMass.IntegralAffineTarget

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (K : Type u) [Field K] [Algebra κ K]

/-- Same field target owns a nonempty integral affine Noetherian-domain chart. -/
theorem residualProductField_integralChart :
    let H := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualProductTarget D)
    ∃ V : H.left.affineOpens, (V.1 : Set H.left).Nonempty ∧ IsIntegral V.1.toScheme ∧
      IsDomain Γ(H.left,V.1) ∧ IsNoetherianRing Γ(H.left,V.1) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := L.residualProductTarget D
  letI : GrpObj H := L.residualProductGroup D
  letI : GrpObj (T.obj H) := Functor.grpObjObj (F := T)
  letI : Nonempty (T.obj H).left := ⟨(η[T.obj H]).left (IsLocalRing.closedPoint K)⟩
  letI := (L.residualProductField_geometry D K).1
  letI := (L.residualProductField_geometry D K).2
  letI : IsNoetherian (T.obj H).left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of K))
      (T.obj H).hom inferInstance inferInstance) }
  letI := L.residualProductField_reduced D K
  exact IntegralAffineTarget.exists_domain (T.obj H).left

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
/-- Entire geometric phi preimage over the domain chart is affine
and its coordinate map is finite type. Flatness is still a separate step. -/
theorem residualProductMap_baseChange_integralChart :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    let H := T.obj (L.residualProductTarget D)
    let f := (T.map (L.residualProductMap D m hm)).left
    ∃ V : H.left.affineOpens, (V.1 : Set H.left).Nonempty ∧
      IsIntegral V.1.toScheme ∧ IsDomain Γ(H.left,V.1) ∧ IsNoetherianRing Γ(H.left,V.1) ∧
      IsAffineOpen (f ⁻¹ᵁ V.1) ∧ (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.FiniteType := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let f := (T.map (L.residualProductMap D m hm)).left
  letI : IsAffineHom f := MorphismProperty.overPullbackMap (P := @IsAffineHom) _ _
    (L.residualProductMap_affine_quasiCompact_locallyOfFiniteType D m hm).1
  letI : LocallyOfFiniteType f := MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) _ _
    (L.residualProductMap_affine_quasiCompact_locallyOfFiniteType D m hm).2.2
  obtain ⟨V,hV,hI,hD,hN⟩ := L.residualProductField_integralChart D K
  have hA : IsAffineOpen (f ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage _ V.2
  exact ⟨V,hV,hI,hD,hN,hA,f.finiteType_appLE V.2 hA le_rfl⟩
end LocalDensityMass.BasedLattice
