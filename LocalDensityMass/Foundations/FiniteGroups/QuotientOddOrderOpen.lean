import LocalDensityMass.Foundations.FiniteGroups.OddOrderTranslation

/-! Same true geometric q-kernel uses centrality and two-power orders.
Translated odd-order pairs kill kernel points. An odd-order
open and ambient irreducibility remain explicit CONDITIONAL geometry inputs;
the whole possibly nonreduced kernel is not asserted to be the unit scheme. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance oddOpenQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance oddOpenHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance oddOpenNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance oddOpenFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance oddOpenFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance oddOpenFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj
local instance oddOpenqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance oddOpenFieldqHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance

/-- Centrality and kernel two-power orders rule out an
odd-order translated pair for a nonidentity whole geometric kernel point. -/
theorem quotientGeometricKernelPoint_eq_one_of_odd_pair
    (y x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1)
    (hx : Odd (orderOf x)) (ht : Odd (orderOf (y*x))) : y = 1 := by
  let f := GroupSchemeKernel.pointHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm)) (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ))
  let z : f.ker := ⟨y,hy⟩
  obtain ⟨r,hr⟩ := L.quotientFieldKernelPoints_isTwoGroup D m hm (AlgebraicClosure κ) z
  have hp : y^(2^r) = 1 := congrArg Subtype.val hr
  exact OddOrderTranslation.eq_one_of_two_power_odd_orders y x r hp hx ht
    (L.quotientGeometricKernel_points_central D m hm y x hy).symm

/-- Same faithful finite coordinate representation supplies the
odd orders from two explicit eigenbases. No source semisimplicity certificate
or faithful representation is supplied; existence of the pair is conditional. -/
theorem quotientGeometricKernel_faithful_pair_criterion :
    ∃ s : ℕ, ∃ ρ : (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) →* Module.End (AlgebraicClosure κ) (Fin s → AlgebraicClosure κ),
      Function.Injective ρ ∧
      ∀ y x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm),
        y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1 →
        (∃ b : Module.Basis (Fin s) (AlgebraicClosure κ) (Fin s → AlgebraicClosure κ), ∃ a : Fin s → AlgebraicClosure κ, ∀ i, ρ x (b i) = a i • b i) →
        (∃ b : Module.Basis (Fin s) (AlgebraicClosure κ) (Fin s → AlgebraicClosure κ), ∃ a : Fin s → AlgebraicClosure κ, ∀ i, ρ (y*x) (b i) = a i • b i) → y = 1 := by
  obtain ⟨s,ρ,hρ,_⟩ := L.quotientFieldKernel_faithful_eigenbasis_criterion D m hm (AlgebraicClosure κ)
  refine ⟨s,ρ,hρ,?_⟩
  intro y x hy ⟨b,a,ha⟩ ⟨c,d,hd⟩
  exact L.quotientGeometricKernelPoint_eq_one_of_odd_pair D m hm y x hy
    (AlgebraicOddEigenbasis.point_odd_order (k := κ) ρ hρ x b a ha)
    (AlgebraicOddEigenbasis.point_odd_order (k := κ) ρ hρ (y*x) c d hd)

local instance oddOpenQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance oddOpenQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance oddOpenFieldQFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).2

/-- The open-set source endpoint receives only its ordinary explicit
irreducibility/nonempty-open/odd-point geometry. source centrality and
two-power orders construct the entire missing point argument internally. -/
theorem quotientGeometricKernelPoint_eq_one_of_odd_open
    (hirr : IrreducibleSpace ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left)
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → Odd (orderOf x))
    (y : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) : y = 1 := by
  letI := hirr
  obtain ⟨x,hx,ht⟩ := TranslatedOpenPoints.pair_in_open _ y O hO hne
  apply L.quotientGeometricKernelPoint_eq_one_of_odd_pair D m hm y x hy (hodd x hx)
  rw [← (L.quotientGeometricKernel_points_central D m hm y x hy).eq]
  exact hodd (x*y) ht

local instance oddOpenNAffine : IsAffine (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).1
local instance oddOpenNFinite : IsFinite (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernel_geometry D m hm).2.1
local instance oddOpenNFT : LocallyOfFiniteType (L.quotientReducedKernelObject D m hm).hom := inferInstance
local instance oddOpenFieldNAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)).left := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).1
local instance oddOpenFieldNFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).2
local instance oddOpenFieldNReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)).left := (L.quotientReducedKernelField_geometry D m hm (AlgebraicClosure κ)).2.2
local instance oddOpenFieldQAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left := (GeometricComponentModel.field_geometry (K := AlgebraicClosure κ) _).1
local instance oddOpenInclusionHom : IsMonHom (L.quotientReducedKernelInclusion D m hm) := L.quotientReducedKernelInclusion_isMonHom D m hm

variable
    (hirr : IrreducibleSpace ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left)
    (O : Set ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)).left)
    (hO : IsOpen O) (hne : O.Nonempty)
    (hodd : ∀ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm), x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ O → Odd (orderOf x))
include hirr O hO hne hodd

/-- Reduced FT geometry detects the entire true geometric subgroup
inclusion under the explicit open geometry, not just its rational labels. -/
theorem quotientGeometricReducedKernel_eq_one_of_odd_open :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.quotientReducedKernelInclusion D m hm) = 1 := by
  apply AffineGeometricFinite.reduced_maps_ext_closed
  intro p
  rw [MonObj.comp_one]
  apply L.quotientGeometricKernelPoint_eq_one_of_odd_open D m hm hirr O hO hne hodd
  rw [Category.assoc,← Functor.map_comp,L.quotientReducedKernelInclusion_identity D m hm,
    Functor.map_one,MonObj.comp_one]

/-- Every scheme test, including nonreduced/nonaffine tests, sees the
whole trivial inclusion under the same explicit conditional open premise. -/
theorem quotientGeometricReducedKernel_allScheme_of_odd_open
    (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) :
    p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 := by
  rw [L.quotientGeometricReducedKernel_eq_one_of_odd_open D m hm hirr O hO hne hodd,MonObj.comp_one]

/-- The true scalar reduced subgroup is the unit scheme under the
conditional open premise. Its inverse is the group unit. No
connectedness of this finite subgroup or reduction of the whole kernel. -/
def quotientGeometricReducedKernelUnitIsoOfOddOpen :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) := by
  let F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
  let i := F.map (L.quotientReducedKernelInclusion D m hm)
  letI := L.quotientReducedKernelInclusion_closed D m hm
  letI : IsClosedImmersion i.left := MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ inferInstance
  letI : Mono i := Over.mono_of_mono_left _
  refine ⟨toUnit _,η[_],?_,Subsingleton.elim _ _⟩
  apply (cancel_mono i).mp
  rw [show i = 1 from L.quotientGeometricReducedKernel_eq_one_of_odd_open D m hm hirr O hO hne hodd,
    MonObj.comp_one,Category.id_comp]
end LocalDensityMass.BasedLattice
