import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineSplitFramePivots

/-! Affine pivot refinement for families on arbitrary Scheme bases.
Whole carrier normalization is the same old canonical comparison. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Endpoint normalization preserves the exact whole canonical composition. -/
theorem wholeIso_receiving_comp {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B E : C} (a : A ≅ B) (r : B ≅ E)
    {P Q T : D} (s : F.obj A ≅ P) (c : P ≅ Q) (d : F.obj B ≅ Q) (t : Q ≅ T)
    (h : c = s.symm ≪≫ F.mapIso a ≪≫ d) :
    F.mapIso (a ≪≫ r) ≪≫ (F.mapIso r).symm ≪≫ d ≪≫ t = s ≪≫ c ≪≫ t := by
  rw [h]
  apply Iso.ext
  simp only [Functor.mapIso_trans, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- The entire family map composes through the pullback composition comparison. -/
theorem wholeIso_family_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) (s : F ⋙ G ≅ H)
    {M P : C} (i : M ⟶ P) {Q : D} {T : E}
    (a : F.obj P ≅ Q) (b : G.obj Q ≅ T) (c : H.obj P ≅ T)
    (h : G.map a.hom ≫ b.hom = (s.app P).hom ≫ c.hom) :
    G.map (F.map i ≫ a.hom) ≫ b.hom =
      (s.app M).hom ≫ H.map i ≫ c.hom := by
  have hn : G.map (F.map i) ≫ (s.app P).hom = (s.app M).hom ≫ H.map i :=
    s.hom.naturality i
  rw [G.map_comp, Category.assoc, h, ← Category.assoc, hn, Category.assoc]

/-- A comparison Iso transports the same pivot invertibility. -/
theorem wholeIso_pivot_transport {C : Type*} [Category C] {M N E G : C}
    (a : M ≅ N) (i : M ⟶ E) (j : N ⟶ E) (r : E ⟶ G)
    (h : i = a.hom ≫ j) (hp : IsIso (i ≫ r)) : IsIso (j ≫ r) := by
  letI := hp
  have hj : j ≫ r = a.inv ≫ (i ≫ r) := by
    rw [h, ← Category.assoc, a.inv_hom_id_assoc]
  rw [hj]
  infer_instance

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The same global-section tensor-carrier sheaf on ANY base Scheme. -/
abbrev nativeFamilyCarrier (X : Over (NaiveOrthogonal.Base (A := k))) :=
  pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ

/-- On the same OLD glued Scheme this is literally the established global atlas carrier. -/
theorem nativeFamilyCarrier_atlas :
    nativeFamilyCarrier (V := V) (basisGluedOver (k := k) (V := V) (I := I) (J := J)) =
      atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) := rfl

variable {X : Over (NaiveOrthogonal.Base (A := k))}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (j : NaiveOrthogonal.affineTest (A := k) R ⟶ X)

/-- The canonical entire receiving carrier, normalized to the old affine carrier. -/
def nativeAffineCarrierIso :
    (Scheme.Modules.pullback j.left).obj (nativeFamilyCarrier (V := V) X) ≅
      carrierSheaf (k := k) (V := V) R :=
  canonicalCarrierSheafTestChangeIso (V := V) j ≪≫ affineReceivingCarrierIso (k := k) (V := V) R

/-- Restrict the family through the same entire carrier, without a chosen frame. -/
def nativeAffineFamilyInclusion (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X) :
    (Scheme.Modules.pullback j.left).obj M ⟶ carrierSheaf (k := k) (V := V) R :=
  (Scheme.Modules.pullback j.left).map i ≫ (nativeAffineCarrierIso (V := V) j).hom

/-- Whole carrier Iso composition, with both maps retained. -/
theorem nativeAffineCarrierIso_comp
    (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R) :
    (Scheme.Modules.pullback f.left).mapIso (nativeAffineCarrierIso (V := V) j) ≪≫
      affineTestCarrierIso (V := V) f =
        (Scheme.Modules.pullbackComp f.left j.left).app (nativeFamilyCarrier (V := V) X) ≪≫
          nativeAffineCarrierIso (V := V) (f ≫ j) :=
  wholeIso_receiving_comp (Scheme.Modules.pullback f.left)
    (canonicalCarrierSheafTestChangeIso (V := V) j) (affineReceivingCarrierIso (k := k) (V := V) R)
    ((Scheme.Modules.pullbackComp f.left j.left).app (nativeFamilyCarrier (V := V) X))
    (canonicalCarrierSheafTestChangeIso (V := V) (f ≫ j))
    (canonicalCarrierSheafTestChangeIso (V := V) f) (affineReceivingCarrierIso (k := k) (V := V) S)
    (canonicalCarrierSheafTestChangeIso_comp X _ _ j f)

/-- The iterated receiving family is the DIRECT restriction of the same global family. -/
theorem nativeAffineFamilyInclusion_comp (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := V) X)
    (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R) :
    affineFamilyTestInclusion f ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) =
        ((Scheme.Modules.pullbackComp f.left j.left).app M).hom ≫
          nativeAffineFamilyInclusion (f ≫ j) M i := by
  exact wholeIso_family_comp (Scheme.Modules.pullback j.left) (Scheme.Modules.pullback f.left)
    (Scheme.Modules.pullback (f.left ≫ j.left)) (Scheme.Modules.pullbackComp f.left j.left) i
    (nativeAffineCarrierIso (V := V) j) (affineTestCarrierIso (V := V) f)
    (nativeAffineCarrierIso (V := V) (f ≫ j))
    (congrArg Iso.hom (nativeAffineCarrierIso_comp (V := V) j f))

variable (b : Basis (I ⊕ J) k V) (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
  (e : (Scheme.Modules.pullback j.left).obj M ≅ graphSheaf (I := I) R)

/-- The OLD principal localization followed by the affine chart map. -/
def nativeAffinePivotMap (σ : Equiv.Perm (I ⊕ J)) :
    NaiveOrthogonal.affineTest (A := k)
      (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)) ⟶ X :=
  RepresentationProjectiveCharts.localizationInclusion (k := k)
    (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ) ≫ j

/-- The DIRECT restriction at EACH refined chart has a PROVED OLD pivot. -/
theorem nativeAffinePivotMap_pivot (σ : Equiv.Perm (I ⊕ J)) :
    IsIso (nativeAffineFamilyInclusion (nativeAffinePivotMap j b M i e σ) M i ≫
      graphSheafRetraction (permutationBasis b σ)
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))) := by
  let f := RepresentationProjectiveCharts.localizationInclusion (k := k)
    (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)
  exact wholeIso_pivot_transport ((Scheme.Modules.pullbackComp f.left j.left).app M)
    (affineFamilyTestInclusion f _ (nativeAffineFamilyInclusion j M i))
    (nativeAffineFamilyInclusion (f ≫ j) M i) _
    (nativeAffineFamilyInclusion_comp j M i f)
    (affineFrame_local_pivot R b _ (nativeAffineFamilyInclusion j M i) e σ)

/-- The unique OLD chart classifier presents the DIRECT universal family on each refinement. -/
theorem nativeAffinePivotMap_classification (σ : Equiv.Perm (I ⊕ J)) :
    ∃! q : NaiveOrthogonal.affineTest (A := k)
      (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)) ⟶ object k I J,
      AffineUniversalPresentation
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))
        (permutationBasis b σ)
        ((Scheme.Modules.pullback (nativeAffinePivotMap j b M i e σ).left).obj M)
        (nativeAffineFamilyInclusion (nativeAffinePivotMap j b M i e σ) M i) q :=
  (affineFamily_pivot_iff_universal _ _ _ _).mp (nativeAffinePivotMap_pivot j b M i e σ)

variable (r : carrierSheaf (k := k) (V := V) R ⟶ (Scheme.Modules.pullback j.left).obj M)
  (hr : nativeAffineFamilyInclusion j M i ≫ r = 𝟙 _)

include hr in
/-- Every point in the affine-chart image lies in a refined pivot-chart image. -/
theorem nativeAffinePivotMap_cover (x : X.left) (hx : x ∈ Set.range j.left) :
    ∃ (σ : Equiv.Perm (I ⊕ J))
      (y : (NaiveOrthogonal.affineTest (A := k)
        (Localization.Away (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ))).left),
      (nativeAffinePivotMap j b M i e σ).left y = x := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨σ,y,hy⟩ := affineFrameInclusion_cover R b _ (nativeAffineFamilyInclusion j M i) e r hr z
  refine ⟨σ,y,?_⟩
  change j.left ((RepresentationProjectiveCharts.localizationInclusion (k := k)
    (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)).left y) = x
  rw [hy, hz]

/-- Refining an affine open map retains open immersion. -/
theorem nativeAffinePivotMap_open (hj : IsOpenImmersion j.left) (σ : Equiv.Perm (I ⊕ J)) :
    IsOpenImmersion (nativeAffinePivotMap j b M i e σ).left :=
  @IsOpenImmersion.comp _ _ _
    (RepresentationProjectiveCharts.localizationInclusion (k := k)
      (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)).left j.left
    (RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion (k := k) _) hj


/-- A precise local-frame/splitting condition, with no pivot or classifier supplied. -/
def HasAffineSplitFrames (I : Type) (X : Over (NaiveOrthogonal.Base (A := k)))
    (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X) : Prop :=
  ∀ x : X.left, ∃ (R : CommAlgCat k) (j : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
    IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧
      ∃ (e : (Scheme.Modules.pullback j.left).obj M ≅ graphSheaf (I := I) R)
        (r : carrierSheaf (k := k) (V := V) R ⟶ (Scheme.Modules.pullback j.left).obj M),
        nativeAffineFamilyInclusion j M i ≫ r = 𝟙 _

include b in
/-- Every base point has an affine OLD pivot chart, from the local-frame condition. -/
theorem nativeFamily_pivot_at (h : HasAffineSplitFrames I X M i) (x : X.left) :
    ∃ (R : CommAlgCat k) (g : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
      IsOpenImmersion g.left ∧ x ∈ Set.range g.left ∧
        ∃ c : Basis (I ⊕ J) k V,
          IsIso (nativeAffineFamilyInclusion g M i ≫ graphSheafRetraction c R) := by
  obtain ⟨R,j,hj,hx,e,r,hr⟩ := h x
  obtain ⟨σ,y,hy⟩ := nativeAffinePivotMap_cover j b M i e r hr x hx
  exact ⟨CommAlgCat.of k (Localization.Away
      (affineFrameMinor R b _ (nativeAffineFamilyInclusion j M i) e σ)),
    nativeAffinePivotMap j b M i e σ, nativeAffinePivotMap_open j b M i e hj σ,
    ⟨y,hy⟩, permutationBasis b σ, nativeAffinePivotMap_pivot j b M i e σ⟩

include b in
/-- Every base point has an affine OLD universal chart presentation, unique in that chart. -/
theorem nativeFamily_classification_at (h : HasAffineSplitFrames I X M i) (x : X.left) :
    ∃ (R : CommAlgCat k) (g : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
      IsOpenImmersion g.left ∧ x ∈ Set.range g.left ∧
        ∃ c : Basis (I ⊕ J) k V,
          ∃! q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J,
            AffineUniversalPresentation R c ((Scheme.Modules.pullback g.left).obj M)
              (nativeAffineFamilyInclusion g M i) q := by
  obtain ⟨R,g,hg,hx,c,hc⟩ := nativeFamily_pivot_at b M i h x
  exact ⟨R,g,hg,hx,c,(affineFamily_pivot_iff_universal _ _ _ _).mp hc⟩

section Cover
variable (α : Type u) (Rα : α → CommAlgCat k)
  (jα : ∀ a, NaiveOrthogonal.affineTest (A := k) (Rα a) ⟶ X)
  (hjα : ∀ a, IsOpenImmersion (jα a).left)
  (joint : ∀ x : X.left, ∃ a, ∃ y, (jα a).left y = x)
  (frames : ∀ a, (Scheme.Modules.pullback (jα a).left).obj M ≅ graphSheaf (I := I) (Rα a))
  (splits : ∀ a, carrierSheaf (k := k) (V := V) (Rα a) ⟶
    (Scheme.Modules.pullback (jα a).left).obj M)
  (hsplits : ∀ a, nativeAffineFamilyInclusion (jα a) M i ≫ splits a = 𝟙 _)

include b hjα joint frames splits hsplits in
/-- The affine trivializing cover refines to a pivot OpenCover of the same base. -/
def nativeAffineRefinementCover : X.left.OpenCover := by
  letI : ∀ p : α × Equiv.Perm (I ⊕ J), IsOpenImmersion
      (nativeAffinePivotMap (jα p.1) b M i (frames p.1) p.2).left :=
    fun p => nativeAffinePivotMap_open (jα p.1) b M i (frames p.1) (hjα p.1) p.2
  exact OpenAtlasCartesian.chartCover
    (fun p : α × Equiv.Perm (I ⊕ J) => (NaiveOrthogonal.affineTest (A := k)
      (Localization.Away (affineFrameMinor (Rα p.1) b _
        (nativeAffineFamilyInclusion (jα p.1) M i) (frames p.1) p.2))).left)
    (fun p => (nativeAffinePivotMap (jα p.1) b M i (frames p.1) p.2).left)
    (by
      intro x
      obtain ⟨a,y,hy⟩ := joint x
      obtain ⟨σ,z,hz⟩ := nativeAffinePivotMap_cover (jα a) b M i (frames a) (splits a) (hsplits a) x ⟨y,hy⟩
      exact ⟨(a,σ),z,hz⟩)

/-- Every refined cover map is EXACTLY the old principal inclusion followed by the old affine map. -/
theorem nativeAffineRefinementCover_f (p : α × Equiv.Perm (I ⊕ J)) :
    (nativeAffineRefinementCover b M i α Rα jα hjα joint frames splits hsplits).f p =
      (nativeAffinePivotMap (jα p.1) b M i (frames p.1) p.2).left := rfl

/-- Finite affine trivializations give a finite refined cover. -/
theorem nativeAffineRefinementCover_finite [Finite α] :
    Finite (nativeAffineRefinementCover b M i α Rα jα hjα joint frames splits hsplits).I₀ := by
  change Finite (α × Equiv.Perm (I ⊕ J))
  infer_instance

include hjα joint frames splits hsplits in
/-- An affine framed split trivializing cover supplies the precise pointwise condition. -/
theorem HasAffineSplitFrames_of_cover : HasAffineSplitFrames I X M i := by
  intro x
  obtain ⟨a,y,hy⟩ := joint x
  exact ⟨Rα a,jα a,hjα a,⟨y,hy⟩,frames a,splits a,hsplits a⟩

end Cover
end LocalDensityMass.SubspaceGraphChart
