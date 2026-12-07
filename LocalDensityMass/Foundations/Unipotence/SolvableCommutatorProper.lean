import LocalDensityMass.Foundations.AffineGeometry.Points.CommutatorGeometricPoints

/-! Properness of the same commutator quotient in the solvable branch.
Closed-field point detection supplies nontriviality internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.CommutatorWords
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local instance properClosureGroup : GrpObj (closureObject G) := closureGroup G
local instance properClosureInclusion : IsMonHom (closureInclusion G) := closureInclusion_isMonHom G
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))

/-- Subsingleton base-field points force the entire identity morphism to
be the unit,using reduced finite-type closed-point detection. -/
theorem identity_one_of_subsingleton_points [Subsingleton (P ⟶ G)] :
    (𝟙 G : G ⟶ G) = 1 := by
  letI := ambient_integral G
  letI : Subsingleton (P).left := inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_apply_eq G.hom (Set.univ : Set G.left)
    isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let p : P ⟶ G := Over.homMk (pointOfClosedPoint G.hom x hx)
      (pointOfClosedPoint_comp G.hom x hx)
    have hp : p = 1 := Subsingleton.elim _ _
    have hv := congrArg (fun a : P ⟶ G => a.left (IsLocalRing.closedPoint k)) hp
    have hpx : p.left (IsLocalRing.closedPoint k) = x :=
      pointOfClosedPoint_apply G.hom x hx _
    change x = (1 : G ⟶ G).left x
    rw [hpx] at hv
    have hval : (1 : G ⟶ G).left x = (1 : P ⟶ G).left (IsLocalRing.closedPoint k) := by
      change (η[G]).left ((toUnit G).left x) = (η[G]).left ((toUnit P).left (IsLocalRing.closedPoint k))
      congr 1
      exact Subsingleton.elim _ _
    exact hv.trans hval.symm
  · exact (Over.w (𝟙 G)).trans (Over.w (1 : G ⟶ G)).symm

/-- The noncommutative scheme branch derives its nontrivial
closed-field point group. No point witness is an extra premise. -/
theorem nontrivial_points_of_not_commutative (h : ¬ IsCommMonObj G) :
    Nontrivial (P ⟶ G) := by
  classical
  by_contra hn
  letI : Subsingleton (P ⟶ G) := not_nontrivial_iff_subsingleton.mp hn
  have he := identity_one_of_subsingleton_points G
  apply h
  apply (isCommMonObj_iff_isMulCommutative G).mpr
  intro X
  have hall (p : X ⟶ G) : p = 1 := by
    calc p = p ≫ 𝟙 G := (Category.comp_id p).symm
         _ = p ≫ 1 := congrArg (fun a => p ≫ a) he
         _ = 1 := MonObj.comp_one p
  exact ⟨⟨fun p q => by rw [hall p,hall q]⟩⟩

/-- Exact6.20(b) and solvability make the point image proper. -/
theorem closure_point_range_lt_top [Group.IsSolvable (P ⟶ G)]
    (h : ¬ IsCommMonObj G) :
    (GroupSchemeKernel.pointHom (closureInclusion G) P).range < ⊤ := by
  letI := nontrivial_points_of_not_commutative G h
  rw [closure_points_eq_commutator]
  exact Group.IsSolvable.commutator_lt_top_of_nontrivial _

/-- An base-field point has no lift to same C. -/
theorem exists_point_not_lift [Group.IsSolvable (P ⟶ G)] (h : ¬ IsCommMonObj G) :
    ∃ g : P ⟶ G, ¬ ∃ c : P ⟶ closureObject G, c ≫ closureInclusion G = g := by
  have hn := (closure_point_range_lt_top G h).ne
  by_contra he
  apply hn
  apply top_unique
  intro g _
  obtain ⟨c,hc⟩ := not_not.mp (not_exists.mp he g)
  exact ⟨c,hc⟩

/-- The literal old closed inclusion is not an isomorphism. -/
theorem closure_not_isIso [Group.IsSolvable (P ⟶ G)] (h : ¬ IsCommMonObj G) :
    ¬ IsIso (closureInclusion G) := by
  intro hi
  letI := hi
  obtain ⟨g,hg⟩ := exists_point_not_lift G h
  exact hg ⟨g ≫ inv (closureInclusion G),by simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩

/-- Whole defining ideal is nonzero, without replacing it by a radical. -/
theorem intersection_ne_bot [Group.IsSolvable (P ⟶ G)] (h : ¬ IsCommMonObj G) :
    intersection G ≠ ⊥ := by
  intro he
  obtain ⟨g,hg⟩ := exists_point_not_lift G h
  let p := (ConnectedOpenGroupImage.baseIso (k := k)).hom ≫ g
  have hp : ∀ r ∈ intersection G,
      AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G)
        (p ≫ (ComponentAffine.globalIso G).hom) r = 0 := by
    intro r hr
    have hr0 : r = 0 := by simpa only [he,Ideal.mem_bot] using hr
    rw [hr0,map_zero]
  refine hg ⟨(ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ liftWordPoint G k p hp,?_⟩
  rw [Category.assoc,liftWordPoint_triangle]
  simp only [p,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

/-- Every test group of C inherits solvability through the same closed
group inclusion. No split or quotient-series certificate. -/
theorem closure_points_solvable (X : Over (NaiveOrthogonal.Base (A := k)))
    [Group.IsSolvable (X ⟶ G)] : Group.IsSolvable (X ⟶ closureObject G) := by
  letI : Mono (closureInclusion G) := by
    letI := closure_closed G
    exact Over.mono_of_mono_left _
  apply Group.isSolvable_of_isSolvable_injective (f := GroupSchemeKernel.pointHom (closureInclusion G) X)
  intro p q hpq
  exact (cancel_mono (closureInclusion G)).mp hpq
end LocalDensityMass.CommutatorWords
