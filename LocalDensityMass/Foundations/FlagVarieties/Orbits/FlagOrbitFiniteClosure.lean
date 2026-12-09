import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitBoundary
import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitDimension

/-! Finite global closure dimension and strict boundary-versus-closure drop.
Equality of the closure dimension with the orbit dimension remains separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteTypeGlobalDimension
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

/-- A finite-type algebra has a concrete finite natural global dimension bound.
The polynomial quotient is constructed. No domain or nonzero-ring premise is needed. -/
theorem ring_bound [Algebra.FiniteType k R] : ∃ n : ℕ, ringKrullDim R ≤ (n : WithBot ENat) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k R)
  refine ⟨n,(ringKrullDim_le_of_surjective f.toRingHom hf).trans_eq ?_⟩
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]

attribute [local instance] Over.cartesianMonoidalCategory
variable (Z : Over (NaiveOrthogonal.Base (A := k))) [LocallyOfFiniteType Z.hom]

/-- The affine Gamma ring gives a finite global dimension bound for this Scheme. -/
theorem affine_bound [IsAffine Z.left] :
    ∃ n : ℕ, topologicalKrullDim Z.left ≤ (n : WithBot ENat) := by
  letI := ComponentAffine.globalFiniteType Z
  obtain ⟨n,hn⟩ := ring_bound (k := k) (R := NaiveOrthogonal.globalRing Z)
  refine ⟨n,?_⟩
  exact ((Z.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)).trans_le hn

/-- Every finite global irreducible-closed chain is detected in one member of an open cover. -/
theorem le_of_open_cover {Index : Type u} (Y : Scheme.{u}) (U : Index → Y.Opens)
    (hcover : ∀ x : Y, ∃ i, x ∈ U i) (d : WithBot ENat)
    (hbound : ∀ i, topologicalKrullDim (U i).toScheme ≤ d) :
    topologicalKrullDim Y ≤ d := by
  apply iSup_le
  intro p
  obtain ⟨x,hx⟩ := (p 0).isIrreducible.nonempty
  obtain ⟨i,hxi⟩ := hcover x
  have hp (a : Fin (p.length+1)) : ((p a : Set Y) ∩ Set.range (U i).ι).Nonempty :=
    ⟨x,p.strictMono.monotone (Fin.zero_le a) hx,⟨⟨x,hxi⟩,rfl⟩⟩
  let q : LTSeries (IrreducibleCloseds (U i).toScheme) :=
    { length := p.length
      toFun := fun a => OpenChartDimension.restrict (U i).ι (U i).ι.isOpenEmbedding (p a) (hp a)
      step := fun a => OpenChartDimension.restrict_lt (U i).ι (U i).ι.isOpenEmbedding
        (hp a.castSucc) (hp a.succ) (p.step a) }
  exact (Order.LTSeries.length_le_krullDim q).trans (hbound i)

/-- Compactness extracts a finite affine subcover; finite type supplies each whole chart bound. -/
theorem compact_bound [CompactSpace Z.left] :
    ∃ n : ℕ, topologicalKrullDim Z.left ≤ (n : WithBot ENat) := by
  classical
  have hc (x : Z.left) : ∃ V : Z.left.affineOpens, x ∈ V.1 := by
    obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ := Z.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨⟨V,hV⟩,hx⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : Z.left.affineOpens => (V.1 : Set Z.left)) (fun V => V.1.isOpen) (by
      intro x _; obtain ⟨V,hV⟩ := hc x; exact Set.mem_iUnion.mpr ⟨V,hV⟩)
  have hV (V : Z.left.affineOpens) : ∃ n : ℕ, topologicalKrullDim V.1.toScheme ≤ (n : WithBot ENat) := by
    let W : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (V.1.ι ≫ Z.hom)
    letI : IsAffine W.left := V.2
    letI : LocallyOfFiniteType W.hom := by dsimp [W]; infer_instance
    exact affine_bound W
  choose n hn using hV
  refine ⟨∑ V ∈ t, n V,?_⟩
  apply le_of_open_cover Z.left (fun V : {V // V ∈ t} => V.val.1)
  · intro x
    obtain ⟨V,hV,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨V,hV⟩,hx⟩
  · intro V
    exact (hn V.val).trans (by exact_mod_cast Finset.single_le_sum (fun V _ => Nat.zero_le (n V)) V.property)

/-- A nonempty Scheme with a natural global bound has a finite natural dimension. -/
theorem nat_dimension_of_bound (Y : Scheme.{u}) [Nonempty Y]
    (n : ℕ) (hn : topologicalKrullDim Y ≤ (n : WithBot ENat)) :
    ∃ d : ℕ, topologicalKrullDim Y = (d : WithBot ENat) := by
  let x := Classical.arbitrary Y
  let T : IrreducibleCloseds Y := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  letI : Nonempty (IrreducibleCloseds Y) := ⟨T⟩
  letI : FiniteDimensionalOrder (IrreducibleCloseds Y) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,ne_of_lt (hn.trans_lt (show (n : WithBot ENat) < ⊤ from by
        exact WithBot.coe_lt_coe.mpr (ENat.coe_lt_top n)))⟩
  exact ⟨(LTSeries.longestOf (IrreducibleCloseds Y)).length,
    Order.krullDim_eq_length_of_finiteDimensionalOrder⟩

/-- The whole nonempty compact finite-type Scheme has finite global dimension. -/
theorem compact_nat_dimension [CompactSpace Z.left] [Nonempty Z.left] :
    ∃ d : ℕ, topologicalKrullDim Z.left = (d : WithBot ENat) := by
  obtain ⟨n,hn⟩ := compact_bound Z
  exact nat_dimension_of_bound Z.left n hn
end LocalDensityMass.FiniteTypeGlobalDimension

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



/-- The same integral closure has a finite natural global dimension. -/
theorem quotientFieldFlagOrbitClosure_nat_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ c : ℕ, topologicalKrullDim
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left = (c : WithBot ENat) := by
  let C := L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q
  letI : IsIntegral C.left := L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  letI : LocallyOfFiniteType C.hom := (L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q).1
  letI : IsNoetherian C.left := (L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q).2.1
  exact FiniteTypeGlobalDimension.compact_nat_dimension C

/-- Unconditional strict drop from the boundary to the same closure.
No equality with the orbit dimension is asserted. The empty boundary is included. -/
theorem quotientFieldFlagOrbitBoundary_dimension_lt_closure
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left <
      topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left := by
  letI := L.quotientFieldFlagOrbitClosure_integral D m hm K s bs q
  let i := L.quotientFieldFlagOrbitBoundaryInclusion D m hm K s bs q
  letI : IsClosedImmersion i.left := (L.quotientFieldFlagOrbitBoundary_geometry D m hm K s bs q).2.2.2.2.2.2.2.2
  obtain ⟨c,hc⟩ := L.quotientFieldFlagOrbitClosure_nat_dimension D m hm K s bs q
  rw [hc]
  exact ProperClosedDimension.lt_of_nat_bound i.left i.left.isClosedEmbedding
    (L.quotientFieldFlagOrbitBoundary_proper D m hm K s bs q) c hc.le

/-- The exact finite closure bound and strict boundary inequality are derived together. -/
theorem quotientFieldFlagOrbitBoundary_closure_nat_bound
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ c : ℕ, topologicalKrullDim
      (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left = (c : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left <
        (c : WithBot ENat) := by
  obtain ⟨c,hc⟩ := L.quotientFieldFlagOrbitClosure_nat_dimension D m hm K s bs q
  exact ⟨c,hc,(L.quotientFieldFlagOrbitBoundary_dimension_lt_closure D m hm K s bs q).trans_eq hc⟩

/-- The same orbit open has dimension bounded by the closure dimension. -/
theorem quotientFieldFlagOrbit_dimension_le_closure
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left ≤
      topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left :=
  (ReducedLocallyClosedImage.openPart
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- All finite dimensions retain h=o+t, o≤c and dimB<c. This does NOT assert o=c. -/
theorem quotientFieldFlagOrbitClosure_nat_dimensions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ h o t c : ℕ,
      topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left = (h : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left = (o : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitClosureScheme D m hm K s bs q).left = (c : WithBot ENat) ∧
      h = o+t ∧ o ≤ c ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitBoundaryScheme D m hm K s bs q).left < (c : WithBot ENat) := by
  obtain ⟨h,o,t,hh,ho,ht,ha⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q
  obtain ⟨c,hc,hB⟩ := L.quotientFieldFlagOrbitBoundary_closure_nat_bound D m hm K s bs q
  refine ⟨h,o,t,c,hh,ho,ht,hc,ha,?_,hB⟩
  have hle := L.quotientFieldFlagOrbit_dimension_le_closure D m hm K s bs q
  rw [ho,hc] at hle
  exact_mod_cast hle

end LocalDensityMass.BasedLattice
