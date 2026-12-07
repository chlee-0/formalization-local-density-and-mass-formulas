import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitImage
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen

/-! Local closedness from constructible images and whole translations. -/
noncomputable section
open Topology Set TopologicalSpace
namespace LocalDensityMass.ConstructibleHomogeneousSubset
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [JacobsonSpace X]
  {ι : Type*} (e : ι → X ≃ₜ X) (S : Set X)

/-- Translates of an open cover the closed points of a dense constructible
subset. A constructible remainder detects all nonclosed points as well. -/
theorem isOpen_of_dense (hc : IsConstructible S) (hd : Dense S) (hne : S.Nonempty)
    (hst : ∀ i, e i '' S = S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, IsClosed ({x} : Set X) → IsClosed ({y} : Set X) →
      ∃ i, e i x = y) : IsOpen S := by
  letI : Nonempty X := ⟨hne.choose⟩
  obtain ⟨U,hU,hUn,hUS⟩ := ConstructibleInterior.exists_open S hc hd
  let V : Set X := ⋃ i, e i '' U
  have hV : IsOpen V := isOpen_iUnion fun i => (e i).isOpenMap _ hU
  have hVS : V ⊆ S := by
    rintro x ⟨_,⟨i,rfl⟩,hx⟩
    rw [← hst i]
    exact Set.image_mono hUS hx
  obtain ⟨u,hu,huc⟩ := nonempty_inter_closedPoints hUn hU.isLocallyClosed
  have hclosed : ∀ x ∈ S, IsClosed ({x} : Set X) → x ∈ V := by
    intro x hx hxc
    obtain ⟨i,hi⟩ := ht u (hUS hu) x hx huc hxc
    exact Set.mem_iUnion.mpr ⟨i,u,hu,hi⟩
  have hVc : IsConstructible V := (NoetherianSpace.isCompact V).isConstructible hV
  have hSV : S ⊆ V := by
    intro x hx
    by_contra hn
    obtain ⟨z,hz,hzc⟩ := ConstructibleImage.exists_closed (S \ V)
      (hc.sdiff hVc) ⟨x,hx,hn⟩
    exact hz.2 (hclosed z hz.1 hzc)
  rw [Set.Subset.antisymm hSV hVS]
  exact hV

/-- Invariance and transitivity ON IMAGE closed points suffice for local
closedness. No transitivity on the entire closure or irreducibility is assumed. -/
theorem isLocallyClosed (hc : IsConstructible S)
    (hst : ∀ i, e i '' S = S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, IsClosed ({x} : Set X) → IsClosed ({y} : Set X) →
      ∃ i, e i x = y) : IsLocallyClosed S := by
  by_cases hne : S.Nonempty
  · let Y := ↥(closure S)
    let C : Set Y := Subtype.val ⁻¹' S
    have hemb : IsClosedEmbedding (Subtype.val : Y → X) :=
      isClosed_closure.isClosedEmbedding_subtypeVal
    letI : JacobsonSpace Y := JacobsonSpace.of_isClosedEmbedding hemb
    have hp : ∀ i, e i ⁻¹' S = S := by
      intro i
      calc
        e i ⁻¹' S = e i ⁻¹' (e i '' S) := congrArg (fun t => e i ⁻¹' t) (hst i).symm
        _ = S := Set.preimage_image_eq _ (e i).injective
    have hpcl : ∀ i, e i ⁻¹' closure S = closure S := by
      intro i
      rw [(e i).preimage_closure,hp i]
    let ec : ι → Y ≃ₜ Y := fun i => (e i).sets (hpcl i).symm
    have hC : IsConstructible C := hc.preimage_of_isClosedEmbedding hemb
      (NoetherianSpace.isCompact _)
    have hd : Dense C := by
      rw [Subtype.dense_iff]
      change closure S ⊆ closure (Subtype.val '' (Subtype.val ⁻¹' S))
      rw [Set.image_preimage_eq_inter_range,Subtype.range_val,
        Set.inter_eq_left.mpr (subset_closure : S ⊆ closure S)]
    have hn : C.Nonempty := ⟨⟨hne.choose,subset_closure hne.choose_spec⟩,hne.choose_spec⟩
    have hs : ∀ i, ec i '' C = C := by
      intro i
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change e i y.val ∈ S
        exact (Set.ext_iff.mp (hst i) (e i y.val)).mp ⟨y.val,hy,rfl⟩
      · intro hx
        obtain ⟨y,rfl⟩ := (ec i).surjective x
        refine ⟨y,?_,rfl⟩
        change y.val ∈ S
        exact (Set.ext_iff.mp (hp i) y.val).mp hx
    have htC : ∀ x ∈ C, ∀ y ∈ C, IsClosed ({x} : Set Y) → IsClosed ({y} : Set Y) →
        ∃ i, ec i x = y := by
      intro x hx y hy hxc hyc
      have hxX : IsClosed ({x.val} : Set X) := by
        simpa only [Set.image_singleton] using hemb.isClosedMap _ hxc
      have hyX : IsClosed ({y.val} : Set X) := by
        simpa only [Set.image_singleton] using hemb.isClosedMap _ hyc
      obtain ⟨i,hi⟩ := ht x.val hx y.val hy hxX hyX
      exact ⟨i,Subtype.ext hi⟩
    exact isLocallyClosed_iff_isOpen_preimage_val_closure.mpr
      (isOpen_of_dense ec C hC hd hn hs htC)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty.isLocallyClosed
/-- Constructibility lets closedness on the CLOSED-point subspace detect whole closedness. -/
theorem isClosed_of_closedPoints (hc : IsConstructible S)
    (h : IsClosed ((Subtype.val : closedPoints X → X) ⁻¹' S)) : IsClosed S := by
  obtain ⟨C,hC,hCS⟩ := IsInducing.subtypeVal.isClosed_iff.mp h
  have hCc : IsConstructible C := by
    have hcomp : IsConstructible Cᶜ := (NoetherianSpace.isCompact Cᶜ).isConstructible hC.isOpen_compl
    simpa only [compl_compl] using hcomp.compl
  have heq : S = C := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      obtain ⟨z,hz,hzc⟩ := ConstructibleImage.exists_closed (S \ C) (hc.sdiff hCc) ⟨x,hx,hn⟩
      exact hz.2 ((Set.ext_iff.mp hCS ⟨z,hzc⟩).mpr hz.1)
    · intro x hx
      by_contra hn
      obtain ⟨z,hz,hzc⟩ := ConstructibleImage.exists_closed (C \ S) (hCc.sdiff hc) ⟨x,hx,hn⟩
      exact hz.2 ((Set.ext_iff.mp hCS ⟨z,hzc⟩).mp hz.1)
  exact heq ▸ hC
end LocalDensityMass.ConstructibleHomogeneousSubset

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- The OLD regular map retains its value on every Scheme test. -/
theorem quotientFieldFlagClosedRegularMap_tests (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    z ≫ L.quotientFieldFlagClosedRegularMap D m hm K s d g =
      lift (toUnit X ≫ g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) z ≫
        L.quotientFieldFiniteFlagTransform D m hm K s d := by
  simp only [quotientFieldFlagClosedRegularMap,← Category.assoc,
    comp_lift,comp_toUnit,toUnit_unit,Category.id_comp,Category.comp_id]

/-- Both regular Scheme maps are whole inverses, from the OLD all-test law. -/
theorem quotientFieldFlagClosedRegularMap_inverse (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    L.quotientFieldFlagClosedRegularMap D m hm K s d g ≫
      L.quotientFieldFlagClosedRegularMap D m hm K s (!d) g = 𝟙 _ := by
  rw [L.quotientFieldFlagClosedRegularMap_tests D m hm K s]
  exact L.quotientFieldFiniteFlagTransform_inverse D m hm K s d
    (L.quotientFieldFiniteFlagSpace D m hm K s)
    (toUnit _ ≫ g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) (𝟙 _)

/-- Whole regular Scheme Iso, not only a homeomorphism of closed points. -/
def quotientFieldFlagClosedRegularIso
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    L.quotientFieldFiniteFlagSpace D m hm K s ≅
      L.quotientFieldFiniteFlagSpace D m hm K s where
  hom := L.quotientFieldFlagClosedRegularMap D m hm K s false g
  inv := L.quotientFieldFlagClosedRegularMap D m hm K s true g
  hom_inv_id := L.quotientFieldFlagClosedRegularMap_inverse D m hm K s false g
  inv_hom_id := L.quotientFieldFlagClosedRegularMap_inverse D m hm K s true g

/-- Left translation and target regular Iso commute with the whole orbit map. -/
theorem quotientFieldFlagClosedOrbitMap_equivariant
    (q : L.quotientFieldFlagClass D m hm K s (X := P))
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (RepresentationProjectiveCharts.orbitSourceTranslation
      (L.quotientFieldAmbientConnectedObject D m hm K) g).hom ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
    L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q ≫
      (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom := by
  change _ = _ ≫ L.quotientFieldFlagClosedRegularMap D m hm K s false g
  rw [L.quotientFieldFlagClosedRegularMap_tests D m hm K s]
  simp only [quotientFieldFlagClosedOrbitMap]
  rw [L.quotientFieldFiniteFlagTransform_ordered_mul D m hm K s false]
  simp only [RepresentationProjectiveCharts.orbitSourceTranslation,← Category.assoc,
    comp_lift,MonObj.mul_comp,Category.id_comp,Category.comp_id,
    comp_toUnit,toUnit_unit,Bool.false_eq_true,ite_false]

/-- Whole scheme-point image invariance, using the equivariant Scheme Isos. -/
theorem quotientFieldFlagClosedOrbitMap_image_stable
    (q : L.quotientFieldFlagClass D m hm K s (X := P))
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left ''
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left =
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left :=
  OrbitTranslationGeometry.image_stable
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    ((Over.forget _).mapIso (RepresentationProjectiveCharts.orbitSourceTranslation
      (L.quotientFieldAmbientConnectedObject D m hm K) g))
    ((Over.forget _).mapIso (L.quotientFieldFlagClosedRegularIso D m hm K s g))
    (congrArg (fun t => t.left)
      (L.quotientFieldFlagClosedOrbitMap_equivariant D m hm K s bs q g))

/-- The entire orbit-image closure is invariant, with no claim of boundary transitivity. -/
theorem quotientFieldFlagClosedOrbitMap_closure_stable
    (q : L.quotientFieldFlagClass D m hm K s (X := P))
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left ''
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) =
      closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) := by
  change (Scheme.homeoOfIso ((Over.forget _).mapIso
    (L.quotientFieldFlagClosedRegularIso D m hm K s g))) '' _ = _
  rw [Homeomorph.image_closure]
  exact congrArg closure (L.quotientFieldFlagClosedOrbitMap_image_stable D m hm K s bs q g)

/-- Rational lifts give transitivity only ON CLOSED points of the whole image. -/
theorem quotientFieldFlagClosedOrbitMap_closed_transitive
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    ∀ x ∈ Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left,
    ∀ y ∈ Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left,
    IsClosed ({x} : Set (L.quotientFieldFiniteFlagSpace D m hm K s).left) →
    IsClosed ({y} : Set (L.quotientFieldFiniteFlagSpace D m hm K s).left) →
    ∃ g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom.left x = y := by
  intro x hx y hy hxc hyc
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  let px : P ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
    Over.homMk (pointOfClosedPoint _ x hxc) (pointOfClosedPoint_comp _ x hxc)
  let py : P ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
    Over.homMk (pointOfClosedPoint _ y hyc) (pointOfClosedPoint_comp _ y hyc)
  have hxv : px.left (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply _ _ _ _
  have hyv : py.left (IsLocalRing.closedPoint K) = y := pointOfClosedPoint_apply _ _ _ _
  obtain ⟨a,ha⟩ := ClosedPoints.point_lift
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) px
    (by rw [hxv];exact hx)
  obtain ⟨b,hb⟩ := ClosedPoints.point_lift
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) py
    (by rw [hyv];exact hy)
  refine ⟨b*a⁻¹,?_⟩
  have h : px ≫ (L.quotientFieldFlagClosedRegularIso D m hm K s (b*a⁻¹)).hom = py := by
    rw [← ha,← hb,Category.assoc,
      ← L.quotientFieldFlagClosedOrbitMap_equivariant D m hm K s bs,
      ← Category.assoc,ConstructibleOrbitOpen.translation_value,inv_mul_cancel_right]
  have hh := congrArg (fun t => t.left (IsLocalRing.closedPoint K)) h
  change (L.quotientFieldFlagClosedRegularIso D m hm K s (b*a⁻¹)).hom.left
    (px.left (IsLocalRing.closedPoint K)) = py.left (IsLocalRing.closedPoint K) at hh
  rwa [hxv,hyv] at hh

/-- Every whole forward orbit-map image is locally closed, with NO supplied premise. -/
theorem quotientFieldFlagClosedOrbitMap_image_locallyClosed
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    IsLocallyClosed (Set.range
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) := by
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  exact ConstructibleHomogeneousSubset.isLocallyClosed
    (X := (L.quotientFieldFiniteFlagSpace D m hm K s).left)
    (fun g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K =>
      Scheme.homeoOfIso ((Over.forget _).mapIso
        (L.quotientFieldFlagClosedRegularIso D m hm K s g)))
    _ (L.quotientFieldFlagClosedOrbitMap_constructible D m hm K s bs false q)
    (L.quotientFieldFlagClosedOrbitMap_image_stable D m hm K s bs q)
    (L.quotientFieldFlagClosedOrbitMap_closed_transitive D m hm K s bs q)

/-- Every represented class has an actually locally closed rational H(K)-orbit. -/
theorem quotientFieldFlagClosedOrbit_locallyClosed
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    IsLocallyClosed (MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q)) :=
  L.quotientFieldFlagClosedOrbitMap_locallyClosed D m hm K s bs q
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)

/-- All closed-point orbits satisfy the old geometric premise. -/
theorem quotientFieldFlagClosedOrbits_locallyClosed :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    ∀ x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left,
      IsLocallyClosed (MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) x) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  intro x
  obtain ⟨q,rfl⟩ := (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).surjective x
  exact L.quotientFieldFlagClosedOrbit_locallyClosed D m hm K s bs q

/-- Ordered flags have a closed rational orbit, with the local-closedness premise DISCHARGED.
The conclusion is closed in the CLOSED-point subspace. -/
theorem quotientFieldFlag_exists_closedOrbit_unconditional (hs : s.Pairwise (· ≤ ·)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    ∃ x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left,
      IsClosed (MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) x) :=
  L.quotientFieldFlag_exists_closedOrbit D m hm K s bs hs
    (L.quotientFieldFlagClosedOrbits_locallyClosed D m hm K s bs)

/-- Closedness of the rational orbit detects closedness of its whole constructible image. -/
theorem quotientFieldFlagClosedOrbitMap_isClosed_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) ↔
    IsClosed (MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q)) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage D m hm K s bs]
  exact ⟨fun h => h.preimage continuous_subtype_val,
    fun h => ConstructibleHomogeneousSubset.isClosed_of_closedPoints _
      (L.quotientFieldFlagClosedOrbitMap_constructible D m hm K s bs false q) h⟩

/-- An ordered flag space has a whole closed orbit-map image.
This chooses a family class, not a new Borel or a maximum-dimensional stabilizer. -/
theorem quotientFieldFlag_exists_closedWholeOrbit (hs : s.Pairwise (· ≤ ·)) :
    ∃ q : L.quotientFieldFlagClass D m hm K s (X := P),
      IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  obtain ⟨x,hx⟩ := L.quotientFieldFlag_exists_closedOrbit_unconditional D m hm K s bs hs
  obtain ⟨q,rfl⟩ := (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).surjective x
  exact ⟨q,(L.quotientFieldFlagClosedOrbitMap_isClosed_iff D m hm K s bs q).mpr hx⟩

end LocalDensityMass.BasedLattice
