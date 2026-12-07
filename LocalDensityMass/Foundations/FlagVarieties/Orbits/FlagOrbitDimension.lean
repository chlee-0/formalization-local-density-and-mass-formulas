import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitUnitStalk

/-! Global dimension of the homogeneous nonaffine orbit image. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.OpenChartDimension
variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Y → X) (hf : IsOpenEmbedding f)

/-- An open chart meeting a closed irreducible set retains a closed irreducible restriction. -/
def restrict (C : IrreducibleCloseds X) (hC : ((C : Set X) ∩ Set.range f).Nonempty) :
    IrreducibleCloseds Y where
  carrier := f ⁻¹' C
  isIrreducible' := C.isIrreducible.preimage hf hC
  isClosed' := C.isClosed.preimage hf.continuous

/-- Meeting the smaller member suffices to reflect strictness; density alone is not used. -/
theorem restrict_lt {C D : IrreducibleCloseds X}
    (hC : ((C : Set X) ∩ Set.range f).Nonempty)
    (hD : ((D : Set X) ∩ Set.range f).Nonempty) (h : C < D) :
    restrict f hf C hC < restrict f hf D hD := by
  refine lt_iff_le_not_ge.mpr ⟨fun y hy => h.le hy,?_⟩
  intro hDC
  apply h.not_ge
  have hi : ((D : Set X) ∩ Set.range f) ⊆ C := by
    rintro x ⟨hx,⟨y,rfl⟩⟩
    exact hDC hx
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen D.isIrreducible.2
    hf.isOpen_range hD).trans (closure_minimal hi C.isClosed)

/-- The affine basis detects global dimension for arbitrary Schemes. -/
theorem le_of_affine_basis (Z : Scheme.{u}) (d : WithBot ENat)
    (h : ∀ V : Z.affineOpens, topologicalKrullDim V.1.toScheme ≤ d) :
    topologicalKrullDim Z ≤ d := by
  apply iSup_le
  intro p
  obtain ⟨x,hx⟩ := (p 0).isIrreducible.nonempty
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,_⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have hp (k : Fin (p.length+1)) : ((p k : Set Z) ∩ Set.range (Scheme.Opens.ι (X := Z) V)).Nonempty :=
    ⟨x,p.strictMono.monotone (Fin.zero_le k) hx,⟨⟨x,hxV⟩,rfl⟩⟩
  let q : LTSeries (IrreducibleCloseds (Scheme.Opens.toScheme (X := Z) V)) :=
    { length := p.length
      toFun := fun k => restrict (Scheme.Opens.ι (X := Z) V) (Scheme.Opens.ι (X := Z) V).isOpenEmbedding (p k) (hp k)
      step := fun k => restrict_lt (Scheme.Opens.ι (X := Z) V) (Scheme.Opens.ι (X := Z) V).isOpenEmbedding (hp k.castSucc) (hp k.succ) (p.step k) }
  exact (Order.LTSeries.length_le_krullDim q).trans (h ⟨V,hV⟩)

/-- An affine Scheme stalk has dimension at most that of the whole affine Scheme. -/
theorem affine_stalk_le (Z : Scheme.{u}) [IsAffine Z] (x : Z) :
    ringKrullDim (Z.presheaf.stalk x) ≤ topologicalKrullDim Z := by
  let p := Z.isoSpec.hom x
  letI : p.asIdeal.IsPrime := p.isPrime
  let e := (asIso (Z.isoSpec.hom.stalkMap x)).commRingCatIsoToRingEquiv
  let e' := (Spec.stalkIso Γ(Z,⊤) p).commRingCatIsoToRingEquiv
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p.asIdeal)
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
    (Localization.AtPrime p.asIdeal)] at h
  rw [(Z.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)]
  exact (ringKrullDim_eq_of_ringEquiv e.symm).trans_le
    ((ringKrullDim_eq_of_ringEquiv e').trans_le h)

/-- Every Scheme stalk dimension is bounded by the entire Scheme dimension. -/
theorem stalk_le (Z : Scheme.{u}) (x : Z) :
    ringKrullDim (Z.presheaf.stalk x) ≤ topologicalKrullDim Z := by
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,_⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  letI : IsAffine (Scheme.Opens.toScheme (X := Z) V) := hV
  have hs := RationalAffineNeighborhood.stalk_dimension (Scheme.Opens.ι (X := Z) V) ⟨x,hxV⟩
  have hVdim := affine_stalk_le (Scheme.Opens.toScheme (X := Z) V) ⟨x,hxV⟩
  exact hs.symm.trans_le (hVdim.trans (Scheme.Opens.ι (X := Z) V).isOpenEmbedding.isInducing.topologicalKrullDim_le)

end LocalDensityMass.OpenChartDimension

namespace LocalDensityMass.HomogeneousSchemeDimension
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (Z : Over (NaiveOrthogonal.Base (A := k))) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]

/-- Maximal ideals of the affine ring are tested by rational-point stalks. -/
theorem affine_le_of_points (d : WithBot ENat)
    (h : ∀ a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ Z,
      ringKrullDim (Z.left.presheaf.stalk
        (a.left (UnitFibreScheme.fieldPoint (k := k)))) ≤ d) :
    topologicalKrullDim Z.left ≤ d := by
  rw [(Z.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)]
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hM
  letI : M.IsMaximal := hM
  let m : Spec (NaiveOrthogonal.globalRing Z) := ⟨M,inferInstance⟩
  let x := Z.left.isoSpec.inv m
  have hm : IsClosed ({m} : Set (Spec (NaiveOrthogonal.globalRing Z))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mpr hM
  have hx : IsClosed ({x} : Set Z.left) := by
    have hc := Z.left.isoSpec.inv.homeomorph.isClosedMap {m} hm
    rw [Set.image_singleton] at hc
    exact hc
  let a := GroupFlatOpen.point (H := Z) x hx
  have hfp : UnitFibreScheme.fieldPoint (k := k) = IsLocalRing.closedPoint k :=
    @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
  have ha : a.left (UnitFibreScheme.fieldPoint (k := k)) = x := by
    rw [hfp]; exact GroupFlatOpen.point_value x hx
  let e := (asIso (Z.left.isoSpec.inv.stalkMap m)).commRingCatIsoToRingEquiv
  let e' := (Spec.stalkIso (NaiveOrthogonal.globalRing Z) m).commRingCatIsoToRingEquiv
  have he : ringKrullDim (Z.left.presheaf.stalk x) = (M.height : WithBot ENat) :=
    (ringKrullDim_eq_of_ringEquiv (e.trans e')).trans
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M))
  have hb := h a
  rw [ha] at hb
  exact he.symm.trans_le hb

omit [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsAlgClosed k] in
/-- An isomorphism preserves the stalk dimensions at its exact two points. -/
theorem point_stalk_iso (e : Z ≅ Z)
    (a b : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ Z) (hab : a ≫ e.hom = b) :
    ringKrullDim (Z.left.presheaf.stalk (a.left (UnitFibreScheme.fieldPoint (k := k)))) =
      ringKrullDim (Z.left.presheaf.stalk (b.left (UnitFibreScheme.fieldPoint (k := k)))) := by
  have hp : e.hom.left (a.left (UnitFibreScheme.fieldPoint (k := k))) =
      b.left (UnitFibreScheme.fieldPoint (k := k)) :=
    congrArg (fun z => z.left (UnitFibreScheme.fieldPoint (k := k))) hab
  have he := (ringKrullDim_eq_of_ringEquiv
    (asIso (e.hom.left.stalkMap (a.left (UnitFibreScheme.fieldPoint (k := k))))).commRingCatIsoToRingEquiv).symm
  rw [hp] at he
  exact he

omit [IsAffine Z.left] in
/-- Rational transitivity proves global dimension equals the specified point stalk.
The Scheme need not be affine, separated, reduced, irreducible or a group. -/
theorem global_eq_point (a0 : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ Z)
    (htrans : ∀ a b : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ Z,
      ∃ e : Z ≅ Z, a ≫ e.hom = b) :
    topologicalKrullDim Z.left = ringKrullDim
      (Z.left.presheaf.stalk (a0.left (UnitFibreScheme.fieldPoint (k := k)))) := by
  apply le_antisymm
  · apply OpenChartDimension.le_of_affine_basis
    intro V
    let U : Over (NaiveOrthogonal.Base (A := k)) := Over.mk (V.1.ι ≫ Z.hom)
    let j : U ⟶ Z := Over.homMk V.1.ι rfl
    letI : IsAffine U.left := V.2
    letI : LocallyOfFiniteType U.hom := by dsimp [U]; infer_instance
    apply affine_le_of_points U
    intro a
    obtain ⟨e,he⟩ := htrans (a ≫ j) a0
    have hs := RationalAffineNeighborhood.stalk_dimension V.1.ι
      (a.left (UnitFibreScheme.fieldPoint (k := k)))
    exact (hs.trans (point_stalk_iso Z e (a ≫ j) a0 he)).le
  · exact OpenChartDimension.stalk_le Z.left _

end LocalDensityMass.HomogeneousSchemeDimension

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


/-- The same nonaffine orbit dimension equals every rational-point stalk dimension. -/
theorem quotientFieldFlagOrbit_dimension_eq_point_stalk
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left =
      ringKrullDim ((L.quotientFieldFlagOrbitScheme D m hm K s bs q).left.presheaf.stalk
        (a.left (UnitFibreScheme.fieldPoint (k := K)))) := by
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).1
  apply HomogeneousSchemeDimension.global_eq_point _ a
  intro p r
  obtain ⟨g,hg⟩ := L.quotientFieldFlagOrbitTranslation_transitive D m hm K s bs q p r
  exact ⟨L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q g,hg⟩

/-- The H unit supplies the exact basepoint. No new point or orbit is chosen. -/
theorem quotientFieldFlagOrbit_dimension_eq_basepoint_stalk
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    let H := L.quotientFieldAmbientConnectedObject D m hm K
    let O := L.quotientFieldFlagOrbitScheme D m hm K s bs q
    let π := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    topologicalKrullDim O.left = ringKrullDim
      (O.left.presheaf.stalk ((η[H] ≫ π).left (UnitFibreScheme.fieldPoint (k := K)))) :=
  L.quotientFieldFlagOrbit_dimension_eq_point_stalk D m hm K s bs q _

/-- The orbit dimension formula retains the same whole, possibly nonreduced stabilizer. -/
theorem quotientFieldFlagOrbit_dimension_add
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left =
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left +
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left := by
  have h := L.quotientFieldFlagOrbit_dimension_eq_basepoint_add_stabilizer D m hm K s bs q
  have ho := L.quotientFieldFlagOrbit_dimension_eq_basepoint_stalk D m hm K s bs q
  dsimp only at h ho
  rw [← ho] at h
  exact h

/-- Finite natural global dimensions satisfy h=o+t before any subtraction. -/
theorem quotientFieldFlagOrbit_nat_dimensions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ h o t : ℕ,
      topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left = (h : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left = (o : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) ∧
      h = o+t := by
  obtain ⟨h,o,t,hh,ho,ht,hadd⟩ := L.quotientFieldFlagOrbitUnitStalk_nat_dimensions D m hm K s bs q
  refine ⟨h,o,t,hh,?_,ht,hadd⟩
  exact (L.quotientFieldFlagOrbit_dimension_eq_basepoint_stalk D m hm K s bs q).trans ho

/-- Natural subtraction is justified by the proved whole additive equation. -/
theorem quotientFieldFlagOrbit_nat_sub_dimensions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ h o t : ℕ,
      topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left = (h : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left = (o : WithBot ENat) ∧
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left = (t : WithBot ENat) ∧
      h = o+t ∧ t ≤ h ∧ o = h-t := by
  obtain ⟨h,o,t,hh,ho,ht,ha⟩ := L.quotientFieldFlagOrbit_nat_dimensions D m hm K s bs q
  exact ⟨h,o,t,hh,ho,ht,ha,by omega,by omega⟩

/-- At the same chosen complete character flag, the whole stabilizer dimension is that
of the same chosen Borel. This asserts no closedness or maximum property. -/
theorem quotientFieldBorelFlagOrbit_dimension_add
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) :
    topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left =
      topologicalKrullDim (L.quotientFieldFlagOrbitScheme D m hm K
        (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
        (L.quotientFieldFlagBaseClass D m hm K _ bs0
          (L.quotientFieldBorelFlag_ordered D m hm K))).left +
      topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left := by
  have h := L.quotientFieldFlagOrbit_dimension_add D m hm K
    (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
    (L.quotientFieldFlagBaseClass D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K))
  let e := (Over.forget _).mapIso (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0)
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom
  change topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left =
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left at he
  rw [← he] at h
  exact h

end LocalDensityMass.BasedLattice
