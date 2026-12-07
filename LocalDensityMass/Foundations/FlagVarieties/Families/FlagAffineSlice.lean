import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitAction
import LocalDensityMass.Foundations.FiniteGroups.ConnectedFiniteTarget

/-! The finite affine-slice step for the same proper auxiliary orbit.
The invariant affine closed slice is explicit data, not constructed here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite TopologicalSpace Topology
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ProperAffineFixedSlice
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- A nonempty finite-type Scheme over the closed field has a rational map.
The witness is a closed point. No generic point is declared closed. -/
theorem nonempty_rational (N : Over (NaiveOrthogonal.Base (A := K)))
    [LocallyOfFiniteType N.hom] [Nonempty N.left] : Nonempty (P ⟶ N) := by
  letI : JacobsonSpace N.left := LocallyOfFiniteType.jacobsonSpace N.hom
  obtain ⟨x,_,hx⟩ := ConstructibleImage.exists_closed (Set.univ : Set N.left)
    IsConstructible.univ ⟨Classical.choice (inferInstance : Nonempty N.left),Set.mem_univ _⟩
  exact ⟨(ClosedPoints.overEquiv N).symm ⟨x,hx⟩⟩

/-- Rational-point containment detects the entire range in a CLOSED receiver.
Only the source is locally finite type. It need not be reduced or affine. -/
theorem range_subset_of_rational {X N Y : Over (NaiveOrthogonal.Base (A := K))}
    [LocallyOfFiniteType X.hom] (i : N ⟶ Y) [IsClosedImmersion i.left] (f : X ⟶ Y)
    (h : ∀ b : P ⟶ X, (b ≫ f).left (IsLocalRing.closedPoint K) ∈ Set.range i.left) :
    Set.range f.left ⊆ Set.range i.left := by
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hc : IsClosed (f.left ⁻¹' Set.range i.left) :=
    i.left.isClosedEmbedding.isClosed_range.preimage f.left.continuous
  have hp : closedPoints X.left ⊆ f.left ⁻¹' Set.range i.left := by
    intro x hx
    let b := (ClosedPoints.overEquiv X).symm ⟨x,hx⟩
    have hb : b.left (IsLocalRing.closedPoint K) = x := by
      rw [← ClosedPoints.overEquiv_value X b]
      exact congrArg Subtype.val ((ClosedPoints.overEquiv X).apply_symm_apply ⟨x,hx⟩)
    have he := h b
    change f.left (b.left (IsLocalRing.closedPoint K)) ∈ Set.range i.left at he
    rwa [hb] at he
  have hd : closure (closedPoints X.left) = Set.univ := by
    simpa only [Set.univ_inter,closure_univ] using
      (JacobsonSpace.closure_inter_closedPoints_eq_closure
        (isOpen_univ.isLocallyClosed : IsLocallyClosed (Set.univ : Set X.left)))
  have hh := closure_minimal hp hc
  rw [hd] at hh
  rintro _ ⟨x,rfl⟩
  exact hh (Set.mem_univ x)

/-- A reduced connected affine map landing in an affine closed
receiver in a proper Scheme is wholly constant after its rational unit anchor.
Neither the receiver N nor the proper ambient Y is assumed reduced. -/
theorem whole_constant {G N Y : Over (NaiveOrthogonal.Base (A := K))}
    [GrpObj G] [IsAffine G.left] [IsReduced G.left] [ConnectedSpace G.left]
    [IsAffine N.left] [IsProper Y.hom]
    (i : N ⟶ Y) [IsClosedImmersion i.left] (f : G ⟶ Y) (x : P ⟶ N)
    (hanchor : η[G] ≫ f = x ≫ i)
    (hsub : Set.range f.left ⊆ Set.range i.left) :
    f = toUnit G ≫ x ≫ i := by
  letI : IsProper N.hom := by rw [← i.w]; infer_instance
  letI : IsAffineHom N.hom := isAffineHom_of_isAffine N.hom
  letI : IsFinite N.hom := (IsFinite.iff_isProper_and_isAffineHom (f := N.hom)).mpr ⟨inferInstance,inferInstance⟩
  letI : Mono i := Over.mono_of_mono_left _
  have hker : i.left.ker ≤ f.left.ker := ReducedOrbitClosure.ideal_le_ker f.left i.left.ker (by
    simpa only [Scheme.Hom.support_ker] using hsub.trans subset_closure)
  let l : G ⟶ N := Over.homMk (IsClosedImmersion.lift i.left f.left hker) (by
    rw [← i.w,← Category.assoc,IsClosedImmersion.lift_fac]
    exact f.w)
  have hl : l ≫ i = f := Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)
  have hunit : η[G] ≫ l = x := by
    apply (cancel_mono i).mp
    rw [Category.assoc,hl]
    exact hanchor
  let e := ConnectedOpenGroupImage.baseIso (k := K)
  have he : l = toUnit G ≫ x := ConnectedFiniteTarget.maps_eq l (toUnit G ≫ x)
    (e.hom ≫ η[G]) (by
      rw [Category.assoc,hunit]
      simp only [← Category.assoc,comp_toUnit]
      exact congrArg (fun z => z ≫ x) (Subsingleton.elim _ _))
  rw [← hl,he,Category.assoc]

end LocalDensityMass.ProperAffineFixedSlice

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
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (SubspaceGraphChart.complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- A nonempty affine closed slice with rational-point orbit containment
supplies a fixed point for the same Borel regular action on the same auxiliary orbit.
The slice and its rational containment are explicit premises; their existence is not asserted. -/
theorem quotientFieldBorelFlag_fixed_of_affine_closed_slice
    (N : Over (NaiveOrthogonal.Base (A := K))) [IsAffine N.left] [Nonempty N.left]
    (i : N ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0))
    [IsClosedImmersion i.left]
    (hstable : ∀ (x : P ⟶ N) (b : P ⟶ (L.quotientFieldBorel D m hm K).object),
      (lift b (x ≫ i) ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left
          (IsLocalRing.closedPoint K) ∈ Set.range i.left) :
    ∃ y : P ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0),
      ∀ b : P ⟶ (L.quotientFieldBorel D m hm K).object,
        lift b y ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) = y := by
  let B := L.quotientFieldBorelInAmbientConnected D m hm K
  let q := L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0
  let a := L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0 q
  letI := L.quotientFieldBorelProfileFlagMaximumOrbit_proper D m hm K bs0
  letI : IsProper N.hom := by rw [← i.w]; infer_instance
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI : IsAffine (L.quotientFieldBorel D m hm K).object.left := B.affine
  letI : ConnectedSpace (L.quotientFieldBorel D m hm K).object.left := B.connected
  letI : LocallyOfFiniteType (L.quotientFieldBorel D m hm K).object.hom := by
    change LocallyOfFiniteType B.object.hom
    rw [← B.inclusion.w]
    infer_instance
  letI : IsIntegral (L.quotientFieldBorel D m hm K).object.left :=
    BorelSubgroup.integral (L.quotientFieldAmbientConnectedObject D m hm K) B
  obtain ⟨x⟩ := ProperAffineFixedSlice.nonempty_rational N
  let f : (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldFlagOrbitScheme D m hm K _ bs0 q :=
    lift (𝟙 _) (toUnit _ ≫ x ≫ i) ≫ a
  have hu : η[(L.quotientFieldBorel D m hm K).object] ≫ f = x ≫ i := by
    change η[_] ≫ (lift (𝟙 _) (toUnit _ ≫ x ≫ i) ≫ a) = x ≫ i
    simp only [← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,toUnit_unit,Category.id_comp]
    exact L.quotientFieldBorelFlagOrbitAction_one D m hm K _ bs0 q P (x ≫ i)
  have hsub : Set.range f.left ⊆ Set.range i.left := by
    apply ProperAffineFixedSlice.range_subset_of_rational i f
    intro b
    have he : b ≫ f = lift b (x ≫ i) ≫ a := by
      simp only [f,← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,toUnit_unit,Category.id_comp]
    rw [he]
    exact hstable x b
  have hf := ProperAffineFixedSlice.whole_constant i f x hu hsub
  refine ⟨x ≫ i,?_⟩
  intro b
  have he := congrArg (fun z => b ≫ z) hf
  simpa only [f,← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,toUnit_unit,
    Category.id_comp] using he

/-- CONDITIONAL same-Borel reverse bound and chosen closed orbit from
that invariant slice. No point, fixedness or dimension bound is supplied. -/
theorem quotientFieldBorelFlag_bound_and_closed_of_affine_slice
    (N : Over (NaiveOrthogonal.Base (A := K))) [IsAffine N.left] [Nonempty N.left]
    (i : N ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0))
    [IsClosedImmersion i.left]
    (hstable : ∀ (x : P ⟶ N) (b : P ⟶ (L.quotientFieldBorel D m hm K).object),
      (lift b (x ≫ i) ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left
          (IsLocalRing.closedPoint K) ∈ Set.range i.left) :
    (∀ r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := P),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) ∧
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left) := by
  obtain ⟨y,hy⟩ := L.quotientFieldBorelFlag_fixed_of_affine_closed_slice D m hm K bs0 N i hstable
  exact L.quotientFieldBorelFlag_bound_and_closed_of_regular_fixed_maximum D m hm K bs0 y hy

end LocalDensityMass.BasedLattice
