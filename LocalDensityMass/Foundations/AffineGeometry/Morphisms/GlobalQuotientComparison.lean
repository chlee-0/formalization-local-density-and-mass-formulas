import LocalDensityMass.Foundations.GroupSchemes.GlobalDomainComparison

/-! Whole global quotient comparisons under an explicit cokernel property. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TopologicalSpace Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Transport the entire cokernel through the source and carrier Isos. -/
def wholeCokernel_transport {C : Type*} [Category C] [HasZeroMorphisms C]
    {U E T M D : C} (j : U ⟶ E) (p : E ⟶ T) (hp : j ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hp))
    (e : M ≅ U) (c : E ≅ D) (i : M ⟶ D)
    (he : e.hom ≫ j ≫ c.hom = i)
    (hi : i ≫ (c.inv ≫ p) = 0) :
    IsColimit (CokernelCofork.ofπ (c.inv ≫ p) hi) := by
  exact IsCokernel.ofIso j hc _ e.symm c (Iso.refl _)
    (wholeIso_inverse_inclusion e (j ≫ c.hom) i he)
    (by simp only [CokernelCofork.π_ofπ, Iso.refl_hom, Category.comp_id,
      Iso.hom_inv_id_assoc])

/-- Whole zero squares survive an additive pullback functor. -/
theorem wholeFunctor_map_zero_square {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] {U E T : C} (j : U ⟶ E) (p : E ⟶ T)
    (h : j ≫ p = 0) : F.map j ≫ F.map p = 0 :=
  (F.map_comp j p).symm.trans ((congrArg F.map h).trans (F.map_zero _ _))

/-- Whole carrier normalization retains the zero square. -/
theorem wholeIso_normalized_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {U E T D : C} (j : U ⟶ E) (p : E ⟶ T) (hp : j ≫ p = 0)
    (c : E ≅ D) : (j ≫ c.hom) ≫ (c.inv ≫ p) = 0 := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hp]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Over (NaiveOrthogonal.Base (A := k))}
  (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))

/-- The entire universal quotient pulled to the base. -/
abbrev nativeUniversalQuotient := (Scheme.Modules.pullback v.left).obj
  (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J))

/-- The same universal quotient projection through the canonical whole carrier inverse. -/
def nativeUniversalProjection : nativeFamilyCarrier (V := V) X ⟶ nativeUniversalQuotient v :=
  (canonicalCarrierSheafTestChangeIso (V := V) v).inv ≫
    (Scheme.Modules.pullback v.left).map atlasQuotientProjection

/-- The universal inclusion is killed by the entire normalized quotient projection. -/
theorem nativeUniversal_zero : nativeUniversalInclusion v ≫ nativeUniversalProjection v = 0 := by
  exact wholeIso_normalized_zero _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback v.left)
      atlasKernelInclusion atlasQuotientProjection (cokernel.condition _))
    (canonicalCarrierSheafTestChangeIso (V := V) v)

/-- The normalized universal diagram is a cokernel on every base. -/
def nativeUniversalIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeUniversalProjection v) (nativeUniversal_zero v)) := by
  exact wholeCokernel_transport
    ((Scheme.Modules.pullback v.left).map atlasKernelInclusion)
    ((Scheme.Modules.pullback v.left).map atlasQuotientProjection)
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback v.left)
      atlasKernelInclusion atlasQuotientProjection (cokernel.condition _))
    (atlasQuotientPullbackIsColimit v.left) (Iso.refl _)
    (canonicalCarrierSheafTestChangeIso (V := V) v) (nativeUniversalInclusion v)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl) (nativeUniversal_zero v)

variable (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
  (hv : LocallyPresented v M i)

include hv in
/-- The same global family is killed by the same entire pulled universal quotient. -/
theorem nativeGlobalFamily_quotient_zero : i ≫ nativeUniversalProjection v = 0 := by
  calc
    _ = (nativeGlobalSourceIso v M i hv).hom ≫
        nativeUniversalInclusion v ≫ nativeUniversalProjection v :=
      congrArg (fun z => z ≫ nativeUniversalProjection v)
        (nativeGlobalSourceIso_hom_inclusion v M i hv).symm |>.trans (Category.assoc _ _ _)
    _ = 0 := by rw [nativeUniversal_zero, comp_zero]

/-- The same pulled universal quotient is a cokernel of the global inclusion. -/
def nativeGlobalFamilyIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeUniversalProjection v)
      (nativeGlobalFamily_quotient_zero v M i hv)) := by
  exact IsCokernel.ofIso (nativeUniversalInclusion v) (nativeUniversalIsCokernel v) _
    (nativeGlobalSourceIso v M i hv).symm (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using
      nativeGlobalSourceIso_inv_inclusion v M i hv)
    (by simp only [CokernelCofork.π_ofπ, Iso.refl_hom, Category.id_comp, Category.comp_id])

variable {Q : X.left.Modules} (π : nativeFamilyCarrier (V := V) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- An arbitrary cokernel is compared with the same entire universal quotient. -/
def nativeGlobalQuotientIso : Q ≅ nativeUniversalQuotient v :=
  hc.coconePointUniqueUpToIso (nativeGlobalFamilyIsCokernel v M i hv)

/-- The forward whole projection triangle retains the quotient map. -/
theorem nativeGlobalQuotientIso_hom_projection :
    π ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).hom = nativeUniversalProjection v :=
  IsColimit.comp_coconePointUniqueUpToIso_hom hc
    (nativeGlobalFamilyIsCokernel v M i hv) WalkingParallelPair.one

/-- The inverse whole projection triangle retains the quotient map. -/
theorem nativeGlobalQuotientIso_inv_projection :
    nativeUniversalProjection v ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).inv = π :=
  IsColimit.comp_coconePointUniqueUpToIso_inv hc
    (nativeGlobalFamilyIsCokernel v M i hv) WalkingParallelPair.one

/-- The explicit cokernel property forces uniqueness of the whole quotient Iso. -/
theorem nativeGlobalQuotientIso_unique
    (d : Q ≅ nativeUniversalQuotient v) (hd : π ≫ d.hom = nativeUniversalProjection v) :
    d = nativeGlobalQuotientIso v M i hv π hπ hc := by
  apply Iso.ext
  apply Cofork.IsColimit.hom_ext hc
  change π ≫ d.hom = π ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).hom
  exact hd.trans (nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc).symm

include hv hπ hc in
/-- Existence and uniqueness preserve the whole quotient projection diagram. -/
theorem nativeGlobalQuotientIso_existsUnique :
    ∃! d : Q ≅ nativeUniversalQuotient v, π ≫ d.hom = nativeUniversalProjection v :=
  ⟨nativeGlobalQuotientIso v M i hv π hπ hc,
    nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc,
    fun d hd => nativeGlobalQuotientIso_unique v M i hv π hπ hc d hd⟩

/-- The forward triangle names the pulled atlas projection and whole carrier. -/
theorem nativeGlobalQuotientIso_hom_projection_explicit :
    π ≫ (nativeGlobalQuotientIso v M i hv π hπ hc).hom =
      (canonicalCarrierSheafTestChangeIso (V := V) v).inv ≫
        (Scheme.Modules.pullback v.left).map atlasQuotientProjection :=
  nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc

/-- The inverse triangle names the pulled atlas projection and whole carrier. -/
theorem nativeGlobalQuotientIso_inv_projection_explicit :
    (canonicalCarrierSheafTestChangeIso (V := V) v).inv ≫
      (Scheme.Modules.pullback v.left).map atlasQuotientProjection ≫
        (nativeGlobalQuotientIso v M i hv π hπ hc).inv = π := by
  exact (Category.assoc _ _ _).symm.trans
    (nativeGlobalQuotientIso_inv_projection v M i hv π hπ hc)

/-- Every receiving Scheme pulls the entire forward quotient triangle. -/
theorem nativeGlobalQuotientIso_pullback_hom {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    (Scheme.Modules.pullback f).map π ≫
      ((Scheme.Modules.pullback f).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc)).hom =
        (Scheme.Modules.pullback f).map (nativeUniversalProjection v) :=
  ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
    (congrArg (Scheme.Modules.pullback f).map
      (nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc))

/-- Every receiving Scheme pulls the entire inverse quotient triangle. -/
theorem nativeGlobalQuotientIso_pullback_inv {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    (Scheme.Modules.pullback f).map (nativeUniversalProjection v) ≫
      ((Scheme.Modules.pullback f).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc)).inv =
        (Scheme.Modules.pullback f).map π :=
  ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
    (congrArg (Scheme.Modules.pullback f).map
      (nativeGlobalQuotientIso_inv_projection v M i hv π hπ hc))

/-- Every receiving Scheme preserves the supplied cokernel cofork. -/
def nativeFamilyCokernel_pullback {Y : Scheme.{u}} (f : Y ⟶ X.left) :
    IsColimit ((CokernelCofork.ofπ π hπ).map (Scheme.Modules.pullback f)) := by
  letI := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  exact CokernelCofork.mapIsColimit _ hc _

include hv in
/-- The inclusion is PROVED Mono from the same entire global comparison. -/
theorem nativeGlobalFamily_mono : Mono i := by
  haveI : Mono (nativeUniversalInclusion v) :=
    (nativeGlobalSourceIso_exists v M i hv).choose_spec.2
  exact (nativeGlobalSourceIso_hom_inclusion v M i hv) ▸
    (inferInstance : Mono ((nativeGlobalSourceIso v M i hv).hom ≫ nativeUniversalInclusion v))

/-- The source is the whole kernel of the supplied cokernel map. -/
def nativeGlobalFamilyKernel : IsLimit (KernelFork.ofι i hπ) := by
  letI := nativeGlobalFamily_mono v M i hv
  exact Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ π hπ) hc

include hv hπ hc in
/-- At the same classifier both whole comparison Isos are UNIQUE. -/
theorem nativeGlobalFamily_comparisons_existsUnique :
    (∃! e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i) ∧
    (∃! d : Q ≅ nativeUniversalQuotient v, π ≫ d.hom = nativeUniversalProjection v) :=
  ⟨nativeGlobalSourceIso_existsUnique v M i hv,
    nativeGlobalQuotientIso_existsUnique v M i hv π hπ hc⟩

include hπ hc in
/-- Explicit local frames and cokernel exactness give the same unique map and Isos. -/
theorem nativeFamily_existsUnique_globalSourceQuotient
    (b : Basis (I ⊕ J) k V) (hs : HasAffineSplitFrames I X M i) :
    ∃! w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J),
      LocallyPresented w M i ∧
      (∃! e : M ≅ nativeUniversalSource w, e.hom ≫ nativeUniversalInclusion w = i) ∧
      (∃! d : Q ≅ nativeUniversalQuotient w, π ≫ d.hom = nativeUniversalProjection w) := by
  obtain ⟨w, hw, huw⟩ := nativeFamily_existsUnique_globalSource (b := b) M i hs
  refine ⟨w, ⟨hw.1, hw.2, nativeGlobalQuotientIso_existsUnique w M i hw.1 π hπ hc⟩, ?_⟩
  intro z hz
  exact huw z ⟨hz.1, hz.2.1⟩

end LocalDensityMass.SubspaceGraphChart
