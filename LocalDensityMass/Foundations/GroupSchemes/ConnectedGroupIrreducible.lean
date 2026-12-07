import LocalDensityMass.Foundations.FiniteGroups.QuotientOddOrderOpen
import LocalDensityMass.Foundations.GroupSchemes.ConnectedGroupIrreducibleCore

/-! Translated integral opens prove connected reduced closed-field
finite-type group irreducibility. Same Q supplies its connected geometry;
only the odd-order open remains conditional in the kernel endpoint. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
noncomputable section
universe u

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance irreducibleQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance irreducibleHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance irreducibleNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance irreducibleFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance irreducibleFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance irreducibleFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj
local instance irreducibleqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance irreducibleFieldqHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance
local instance irreducibleQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance irreducibleQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance irreducibleQSmooth : Smooth (L.identityRightInvariantObject D m hm).hom := L.identityRightInvariantObject_smooth D m hm
local instance irreducibleFieldQFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).2
local instance irreducibleFieldQAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).1
local instance irreducibleFieldQSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom := by
  change Smooth (pullback.snd (L.identityRightInvariantObject D m hm).hom
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)))
  infer_instance
local instance irreducibleFieldQReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := AffineReducedField.smooth_reduced _
local instance irreducibleFieldQNoetherian : IsNoetherian ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left :=
  { __ := (@LocallyOfFiniteType.isLocallyNoetherian _ (Spec (CommRingCat.of (AlgebraicClosure κ))) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom inferInstance inferInstance) }

/-- Same true canonical Q is irreducible by its connectedness,
reduced geometry, integral opens and translations. No torus/open certificate. -/
theorem identityRightInvariant_geometric_irreducible : IrreducibleSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := by
  letI := L.identityRightInvariant_geometric_fibre_connected D m hm
  exact ConnectedGroupIrreducible.irreducible _

/-- True geometric Q is integral, retaining its scheme. -/
theorem identityRightInvariant_geometric_integral : IsIntegral
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := by
  letI := L.identityRightInvariant_geometric_irreducible D m hm
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → Odd (orderOf x))
include O hO hne hodd

/-- Source irreducibility is constructed internally. Only a nonempty
open of odd-order points remains as the explicit geometric hypothesis. -/
theorem quotientGeometricKernelPoint_eq_one_of_open_orders
    (y : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) : y = 1 :=
  L.quotientGeometricKernelPoint_eq_one_of_odd_open D m hm (L.identityRightInvariant_geometric_irreducible D m hm) O hO hne hodd y hy

/-- Entire true reduced inclusion equals the unit, with ambient geometry
and explicit odd-order open. This remains conditional on that open. -/
theorem quotientGeometricReducedKernel_eq_one_of_open_orders :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 :=
  L.quotientGeometricReducedKernel_eq_one_of_odd_open D m hm (L.identityRightInvariant_geometric_irreducible D m hm) O hO hne hodd

/-- Every scheme test sees the same entire equation, without supplied
ambient irreducibility or receiving-test reducedness/affineness. -/
theorem quotientGeometricReducedKernel_allScheme_of_open_orders
    (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) :
    p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 :=
  L.quotientGeometricReducedKernel_allScheme_of_odd_open D m hm (L.identityRightInvariant_geometric_irreducible D m hm) O hO hne hodd X p

/-- Unit scheme iso under only the explicit odd-order open, with
inverse the retained unit. Whole nonreduced kernel is not killed. -/
def quotientGeometricReducedKernelUnitIsoOfOpenOrders :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) :=
  L.quotientGeometricReducedKernelUnitIsoOfOddOpen D m hm (L.identityRightInvariant_geometric_irreducible D m hm) O hO hne hodd

omit O hO hne hodd in
/-- Finite faithful point representation and source irreducibility
reduce the entire true reduced-kernel inclusion to one nonempty open
of pointwise eigenbases. Existence of that open is not constructed. -/
theorem quotientGeometricReducedKernel_faithful_open_criterion :
    ∃ s : ℕ, ∃ ρ : (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) →* Module.End (AlgebraicClosure κ) (Fin s → AlgebraicClosure κ),
      Function.Injective ρ ∧
      ∀ O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left,
        IsOpen O → O.Nonempty →
        (∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O →
          ∃ b : Module.Basis (Fin s) (AlgebraicClosure κ) (Fin s → AlgebraicClosure κ), ∃ a : Fin s → AlgebraicClosure κ, ∀ i, ρ x (b i) = a i • b i) →
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 := by
  obtain ⟨s,ρ,hρ,_⟩ := L.quotientFieldKernel_faithful_eigenbasis_criterion D m hm (AlgebraicClosure κ)
  refine ⟨s,ρ,hρ,?_⟩
  intro O hO hne hdiag
  apply L.quotientGeometricReducedKernel_eq_one_of_open_orders D m hm O hO hne
  intro x hx
  obtain ⟨b,a,ha⟩ := hdiag x hx
  exact AlgebraicOddEigenbasis.point_odd_order (k := κ) ρ hρ x b a ha
end LocalDensityMass.BasedLattice
