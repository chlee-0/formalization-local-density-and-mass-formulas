import LocalDensityMass.Geometry.Residual.ResidualIdentityUnipotenceExclusion

/-! Geometric reductivity through an unipotent-radical universal
property. Test subgroups are closed group schemes, Smooth and connected,
normal on every scheme test, and universally rational-unipotent. No existence
or equivalence theorem for radicals is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Genuine smooth connected closed normal unipotent subgroup scheme data.
The ordinary group, geometry, inclusion and ALL-test normality are retained. -/
structure NormalUnipotentSubgroup (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] where
  object : Over (NaiveOrthogonal.Base (A := k))
  group : GrpObj object
  inclusion : object ⟶ G
  group_hom : IsMonHom inclusion
  closed : IsClosedImmersion inclusion.left
  affine : IsAffine object.left
  smooth : Smooth object.hom
  connected : ConnectedSpace object.left
  unipotent : IsUnipotent object
  normal : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
    (GroupSchemeKernel.pointHom inclusion X).range.Normal
attribute [instance] NormalUnipotentSubgroup.group NormalUnipotentSubgroup.group_hom
  NormalUnipotentSubgroup.closed NormalUnipotentSubgroup.affine
  NormalUnipotentSubgroup.smooth NormalUnipotentSubgroup.connected

/-- Maximality of an unipotent subgroup: each other smooth connected closed normal unipotent subgroup has a unique group lift. -/
def IsUnipotentRadical {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
    (N : NormalUnipotentSubgroup G) : Prop :=
  ∀ M : NormalUnipotentSubgroup G, ∃! f : M.object ⟶ N.object,
    IsMonHom f ∧ f ≫ N.inclusion = M.inclusion

local instance radicalUnitAffine : IsAffine (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))

/-- The unit group is universally rational-unipotent over ANY field. -/
theorem unit_unipotent : IsUnipotent (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) := by
  intro V _ _ _ _ n b r
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  refine ⟨v,hv,(invariant_iff_all_actions _ b r v).mpr ?_⟩
  intro T _ _ p a
  have hp : p = 1 := Subsingleton.elim _ _
  rw [hp,map_one]
  rfl

/-- The unit subgroup has its closed inclusion, Smooth/connected
scheme geometry and every-test normality. It receives no subgroup certificate. -/
def unitNormalUnipotentSubgroup (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] :
    NormalUnipotentSubgroup G where
  object := 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))
  group := inferInstance
  inclusion := η[G]
  group_hom := inferInstance
  closed := GroupSchemeKernel.unit_closed
  affine := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  smooth := by change Smooth (𝟙 (NaiveOrthogonal.Base (A := k))); infer_instance
  connected := inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))
  unipotent := unit_unipotent
  normal X := by
    have he : (GroupSchemeKernel.pointHom η[G] X).range = ⊥ := by
      apply bot_unique
      rintro g ⟨p,rfl⟩
      change p ≫ η[G] = 1
      have hp : p = 1 := Subsingleton.elim _ _
      rw [hp,MonObj.one_comp]
    rw [he]
    infer_instance

/-- Whole triviality of normal unipotent subgroup maps constructs the
unit radical, including unique group factors and the triangle. -/
theorem unit_isUnipotentRadical_of_exclusion
    (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
    (h : ∀ M : NormalUnipotentSubgroup G, M.inclusion = 1) :
    IsUnipotentRadical (unitNormalUnipotentSubgroup G) := by
  intro M
  letI : GrpObj M.object := M.group
  have ht : IsMonHom (toUnit M.object) := inferInstance
  refine ⟨toUnit M.object,⟨ht,?_⟩,?_⟩
  · change (1 : M.object ⟶ G) = M.inclusion
    exact (h M).symm
  · intro f _
    exact Subsingleton.elim (α := M.object ⟶ 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))) f _

/-- The canonical closure pullback retains its group object. -/
def closureGroup (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] :
    GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) (AlgebraicClosure k))).obj G) :=
  Functor.grpObjObj (F := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) (AlgebraicClosure k)))
attribute [local instance] closureGroup

/-- Base-geometric reductivity: affine FT/Smooth/connected
geometry, true closure-fibre connectedness, and its unit subgroup satisfying
the unipotent-radical universal property. No radical-existence axiom is used. -/
structure IsReductive (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] : Prop where
  affine : IsAffine G.left
  finite_type : LocallyOfFiniteType G.hom
  smooth : Smooth G.hom
  connected : ConnectedSpace G.left
  geometric_connected : ConnectedSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) (AlgebraicClosure k))).obj G).left
  geometric_unit_radical : IsUnipotentRadical (unitNormalUnipotentSubgroup
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) (AlgebraicClosure k))).obj G))
end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance reductiveIdentityGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D

local instance reductiveGeometricIdentityGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.residualIdentityObject D)) := SchemeLinear.closureGroup _

/-- Same H0 has a connected geometric field fibre, from its
retained scalar ring iso and identity-component connectedness. -/
theorem residualIdentity_geometric_fibre_connected : ConnectedSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.residualIdentityObject D)).left := by
  let i := LeftTensorGroup.iso (k := κ) (L.residualIdentityRing D) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.residualIdentityRing D)).left :=
    L.residualIdentity_geometricallyConnected D
  exact i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous

/-- Geometric unit subgroup is an unipotent radical of same H0.
All smooth connected closed normal unipotent geometric subgroup tests and their
unique group factors are schemes over the closure, without descent. -/
theorem residualIdentity_geometric_unit_radical :
    SchemeLinear.IsUnipotentRadical (SchemeLinear.unitNormalUnipotentSubgroup
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.residualIdentityObject D))) := by
  apply SchemeLinear.unit_isUnipotentRadical_of_exclusion
  intro M
  letI : GrpObj M.object := M.group
  letI : IsMonHom M.inclusion := M.group_hom
  exact @residualIdentity_geometric_smooth_unipotent_normal_eq_one
    A F κ _ _ _ _ _ _ _ _ _ _ n L D (AlgebraicClosure κ) _ _ _ _
    M.object M.group M.affine M.smooth M.unipotent M.inclusion M.group_hom (M.normal _)


/-- The group H⁰ is smooth, connected, affine of finite type, and geometrically reductive.
Its geometric unipotent radical is trivial.
This receives no reductivity, radical or unipotence-equivalence certificate. -/
theorem residualIdentity_reductive : SchemeLinear.IsReductive (L.residualIdentityObject D) where
  affine := (L.residualIdentity_geometry D).1
  finite_type := (L.residualIdentity_geometry D).2
  smooth := L.residualIdentity_smooth D
  connected := L.residualIdentity_connected D
  geometric_connected := L.residualIdentity_geometric_fibre_connected D
  geometric_unit_radical := L.residualIdentity_geometric_unit_radical D
end LocalDensityMass.BasedLattice
