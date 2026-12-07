import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitDimension

/-! The orbit boundary and its strict chain bound in the same closure.
A comparison with the dimension of the orbit itself is not supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ProperClosedDimension
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Y → X) (hf : IsClosedEmbedding f) [IrreducibleSpace X]

include hf in
/-- Every chain in the proper closed subspace gains one strict step in the ambient space. -/
theorem length_succ_le (hne : ∃ x, x ∉ Set.range f) (p : LTSeries (IrreducibleCloseds Y)) :
    (p.length + 1 : WithBot ENat) ≤ topologicalKrullDim X := by
  let T : IrreducibleCloseds X := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  let q : LTSeries (IrreducibleCloseds X) :=
    { length := p.length
      toFun := fun k => IrreducibleCloseds.map f hf.continuous (p k)
      step := fun k => IrreducibleCloseds.map_strictMono_of_isInducing hf.isEmbedding.isInducing (p.step k) }
  have hlast : q.last < T := by
    refine lt_iff_le_not_ge.mpr ⟨fun _ _ => Set.mem_univ _,?_⟩
    intro h
    obtain ⟨x,hx⟩ := hne
    apply hx
    have hm : x ∈ closure (f '' (p.last : Set Y)) := h (Set.mem_univ x)
    exact (closure_minimal (Set.image_subset_range _ _) hf.isClosed_range) hm
  have h := Order.LTSeries.length_le_krullDim (q.snoc T hlast)
  simpa only [topologicalKrullDim,RelSeries.snoc_length,q,Nat.cast_add,Nat.cast_one] using h

include hf in
/-- The finite ambient dimension makes the proper closed-subspace bound strict, including empty Y. -/
theorem lt_of_nat_bound (hne : ∃ x, x ∉ Set.range f) (n : ℕ)
    (hn : topologicalKrullDim X ≤ (n : WithBot ENat)) :
    topologicalKrullDim Y < (n : WithBot ENat) := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro p
  have h := (length_succ_le f hf hne p).trans hn
  have hp : p.length+1 ≤ n := by exact_mod_cast h
  omega
end LocalDensityMass.ProperClosedDimension

namespace LocalDensityMass.ReducedOrbitBoundary
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (h : IsLocallyClosed (Set.range f))

/-- The complement of the orbit open in its same reduced closure. -/
def closedSet : TopologicalSpace.Closeds (ReducedOrbitClosure.object f) :=
  ⟨(ReducedLocallyClosedImage.openPart f h : Set (ReducedOrbitClosure.object f))ᶜ,
    (ReducedLocallyClosedImage.openPart f h).isOpen.isClosed_compl⟩

def ideal := Scheme.IdealSheafData.vanishingIdeal (closedSet f h)

def object : Scheme.{u} := (ideal f h).subscheme

def inclusion : object f h ⟶ ReducedOrbitClosure.object f := (ideal f h).subschemeι

theorem inclusion_closed : IsClosedImmersion (inclusion f h) :=
  ReducedOrbitClosure.closed_inclusion _

theorem object_reduced : IsReduced (object f h) :=
  ReducedOrbitClosure.vanishing_subscheme_reduced _

/-- Exact entire range in the same closure, not just its closed points. -/
theorem inclusion_range : Set.range (inclusion f h) =
    (Set.range (ReducedLocallyClosedImage.openPart f h).ι)ᶜ := by
  rw [Scheme.Opens.range_ι]
  exact (ideal f h).range_subschemeι.trans (by simp [ideal,closedSet])

/-- Exact entire ambient boundary: closure of the old whole image minus that image. -/
theorem ambient_range : Set.range (inclusion f h ≫ ReducedOrbitClosure.inclusion f) =
    closure (Set.range f) \ Set.range f := by
  change Set.range ((ReducedOrbitClosure.inclusion f) ∘ (inclusion f h)) = _
  rw [Set.range_comp,inclusion_range]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← ReducedOrbitClosure.inclusion_range]; exact Set.mem_range_self x
    · intro hy
      have hi : ReducedOrbitClosure.inclusion f x ∈ Set.range (ReducedLocallyClosedImage.inclusion f h) := by
        rw [ReducedLocallyClosedImage.inclusion_range]; exact hy
      obtain ⟨z,hz⟩ := hi
      apply hx
      refine ⟨z,?_⟩
      exact (ReducedOrbitClosure.inclusion f).isClosedEmbedding.injective hz
  · rintro ⟨hy,hn⟩
    rw [← ReducedOrbitClosure.inclusion_range] at hy
    obtain ⟨x,rfl⟩ := hy
    refine ⟨x,?_,rfl⟩
    rintro ⟨z,hz⟩
    apply hn
    rw [← ReducedLocallyClosedImage.inclusion_range f h]
    exact ⟨z,congrArg (ReducedOrbitClosure.inclusion f) hz⟩

/-- The same closure is integral when the source is irreducible. -/
theorem closure_integral [IrreducibleSpace X] : IsIntegral (ReducedOrbitClosure.object f) := by
  have hi : IsIrreducible (closure (Set.range f)) := by
    have hr := (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn
    simpa only [Set.image_univ] using hr.closure
  letI : IrreducibleSpace (Set.range (ReducedOrbitClosure.inclusion f)) := by
    rw [ReducedOrbitClosure.inclusion_range]
    exact isIrreducible_iff_irreducibleSpace.mp hi
  letI : IrreducibleSpace (ReducedOrbitClosure.object f) :=
    ((ReducedOrbitClosure.inclusion f).isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff).mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The point witnesses that this boundary is proper in the same closure. -/
theorem proper (x : X) : ∃ z, z ∉ Set.range (inclusion f h) := by
  have hx : f x ∈ closure (Set.range f) := subset_closure (Set.mem_range_self x)
  rw [← ReducedOrbitClosure.inclusion_range] at hx
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  rw [inclusion_range,Scheme.Opens.range_ι]
  change ¬ (ReducedOrbitClosure.inclusion f z ∉ coborder (Set.range f))
  rw [hz]
  exact not_not_intro (subset_coborder (Set.mem_range_self x))

/-- Boundary chains have one more step in the same integral orbit closure. -/
theorem chain_succ_le [IrreducibleSpace X]
    (p : LTSeries (IrreducibleCloseds (object f h))) :
    (p.length + 1 : WithBot ENat) ≤ topologicalKrullDim (ReducedOrbitClosure.object f) := by
  letI := closure_integral f
  letI := inclusion_closed f h
  exact ProperClosedDimension.length_succ_le (inclusion f h)
    (inclusion f h).isClosedEmbedding (proper f h (Classical.arbitrary X)) p

/-- The boundary is strictly below any finite natural bound on the closure dimension.
This supplies no equality between the closure dimension and the orbit dimension. -/
theorem lt_of_closure_nat_bound [IrreducibleSpace X] (n : ℕ)
    (hn : topologicalKrullDim (ReducedOrbitClosure.object f) ≤ (n : WithBot ENat)) :
    topologicalKrullDim (object f h) < (n : WithBot ENat) := by
  letI := closure_integral f
  letI := inclusion_closed f h
  exact ProperClosedDimension.lt_of_nat_bound (inclusion f h)
    (inclusion f h).isClosedEmbedding (proper f h (Classical.arbitrary X)) n hn

/-- Empty boundary is equivalent to closedness of the old entire orbit image. -/
theorem empty_iff_closed : IsEmpty (object f h) ↔ IsClosed (Set.range f) := by
  constructor
  · intro he
    have hset : closure (Set.range f) \ Set.range f = ∅ := by
      rw [← ambient_range f h]
      exact Set.range_eq_empty_iff.mpr he
    exact closure_eq_iff_isClosed.mp ((Set.sdiff_eq_empty.mp hset).antisymm subset_closure)
  · intro hc
    refine ⟨fun x => ?_⟩
    have hx : (inclusion f h ≫ ReducedOrbitClosure.inclusion f) x ∈
        closure (Set.range f) \ Set.range f := by
      rw [← ambient_range f h]; exact Set.mem_range_self x
    rw [hc.closure_eq] at hx
    exact hx.2 hx.1

end LocalDensityMass.ReducedOrbitBoundary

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


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group



/-- The same reduced vanishing-ideal closure, with its structural map. -/
def quotientFieldFlagOrbitClosureScheme
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk (ReducedOrbitClosure.inclusion
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left ≫
      (L.quotientFieldFiniteFlagSpace D m hm K s).hom)

def quotientFieldFlagOrbitClosureInclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  Over.homMk (ReducedOrbitClosure.inclusion
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) rfl

/-- The reduced boundary inside this same closure. -/
def quotientFieldFlagOrbitBoundaryScheme
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk (ReducedOrbitBoundary.inclusion
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q) ≫
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).hom)

def quotientFieldFlagOrbitBoundaryInclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q ⟶
      L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q :=
  Over.homMk (ReducedOrbitBoundary.inclusion
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)) rfl

/-- H geometry proves irreducibility, hence integrality of its same closure. -/
theorem quotientFieldFlagOrbitClosure_integral
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsIntegral (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left := by
  let H := L.quotientFieldAmbientConnectedObject D m hm K
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.2.2
  letI := LocallyOfFiniteType.isLocallyNoetherian H.hom
  letI : IsNoetherian H.left := {}
  letI : IrreducibleSpace H.left := ConnectedGroupIrreducible.irreducible H
  exact ReducedOrbitBoundary.closure_integral _

/-- The same reduced image is integral as a nonempty open of its integral closure. -/
theorem quotientFieldFlagOrbitScheme_integral
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsIntegral (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left := by
  letI : IsIntegral (ReducedOrbitClosure.object
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :=
    L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  letI : Nonempty (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
    ⟨(η[L.quotientFieldAmbientConnectedObject D m hm K] ≫
      L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
        (UnitFibreScheme.fieldPoint (k := K))⟩
  exact isIntegral_of_isOpenImmersion
    (ReducedLocallyClosedImage.openPart
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
      (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)).ι

/-- The exact entire boundary in the flag Scheme. -/
theorem quotientFieldFlagOrbitBoundary_range
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Set.range ((L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q).left =
    closure (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) \ Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left :=
  ReducedOrbitBoundary.ambient_range _ _

/-- The rational H unit witnesses properness of this boundary. -/
theorem quotientFieldFlagOrbitBoundary_proper
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ z, z ∉ Set.range (L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q).left :=
  ReducedOrbitBoundary.proper _ _
    (η[L.quotientFieldAmbientConnectedObject D m hm K].left
      (UnitFibreScheme.fieldPoint (k := K)))

/-- Every boundary chain gains one strict step in the same integral closure.
This does not replace the closure dimension by the orbit dimension. -/
theorem quotientFieldFlagOrbitBoundary_chain_succ_le
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (p : LTSeries (IrreducibleCloseds
      (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left)) :
    (p.length + 1 : WithBot ENat) ≤
      topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left := by
  letI := L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  letI : IsClosedImmersion (L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q).left :=
    ReducedOrbitBoundary.inclusion_closed _ _
  exact ProperClosedDimension.length_succ_le _ (L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q).left.isClosedEmbedding
    (L.quotientFieldFlagOrbitBoundary_proper D m hm K s bs q) p

/-- Empty boundary is equivalent to closedness of the whole orbit-map range. -/
theorem quotientFieldFlagOrbitBoundary_empty_iff_closed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsEmpty (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left ↔
      IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left) :=
  ReducedOrbitBoundary.empty_iff_closed _ _


/-- Closure and boundary geometry, proved from their same closed inclusions. -/
theorem quotientFieldFlagOrbitBoundary_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    let C := L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q
    let B := L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q
    LocallyOfFiniteType C.hom ∧ IsNoetherian C.left ∧ JacobsonSpace C.left ∧
      LocallyOfFiniteType B.hom ∧ IsNoetherian B.left ∧ JacobsonSpace B.left ∧
      IsReduced B.left ∧
      IsClosedImmersion (L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q).left ∧
      IsClosedImmersion (L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q).left := by
  let C := L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q
  let B := L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q
  let iC := L.quotientFieldFlagOrbitClosureInclusion D m hm K s bs q
  let iB := L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q
  letI : IsClosedImmersion iC.left := ReducedOrbitClosure.inclusion_closed _
  letI : IsClosedImmersion iB.left := ReducedOrbitBoundary.inclusion_closed _ _
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  have hC : LocallyOfFiniteType C.hom := by rw [← iC.w]; infer_instance
  letI := hC
  have hB : LocallyOfFiniteType B.hom := by rw [← iB.w]; infer_instance
  letI := hB
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI : NoetherianSpace C.left := iC.left.isEmbedding.isInducing.noetherianSpace
  letI : NoetherianSpace B.left := iB.left.isEmbedding.isInducing.noetherianSpace
  letI := LocallyOfFiniteType.isLocallyNoetherian C.hom
  letI := LocallyOfFiniteType.isLocallyNoetherian B.hom
  exact ⟨hC,{},LocallyOfFiniteType.jacobsonSpace C.hom,hB,{},
    LocallyOfFiniteType.jacobsonSpace B.hom,ReducedOrbitBoundary.object_reduced _ _,
    inferInstance,inferInstance⟩

end LocalDensityMass.BasedLattice
