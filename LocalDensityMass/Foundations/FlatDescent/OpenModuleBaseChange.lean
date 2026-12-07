import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernelLocal

/-! Ring compatibility on the same open cartesian square. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- The open-domain comparison respects the structure-sheaf maps. -/
theorem nativeOpenSquare_ringMap {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) (U : X.Opens) :
    (f.appIso U).inv ≫ g.app (f ''ᵁ U) ≫
      Y.presheaf.map (eqToHom (nativeOpenSquare_image_preimage p q f g h U).symm).op =
      p.app U ≫ (q.appIso (p ⁻¹ᵁ U)).inv := by
  apply (cancel_mono (q.appIso (p ⁻¹ᵁ U)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Scheme.Hom.appIso_hom']
  rw [IsOpenImmersion.app_eq_appIso_inv_app_of_comp_eq p f (q ≫ g) h.w.symm U]
  simp only [Scheme.Hom.comp_app, Scheme.Hom.appLE]
  rw [q.naturality_assoc]
  rw [← W.presheaf.map_comp]
  rfl

/-- Restriction/pushforward base change, with the ring-map square. -/
def nativeOpenSquare_restrictPushforwardIso {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) :
    Scheme.Modules.pushforward g ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor q ⋙ Scheme.Modules.pushforward p := by
  refine SheafOfModules.pushforwardComp _ _ ≪≫ ?_ ≪≫
    (SheafOfModules.pushforwardComp _ _).symm
  refine SheafOfModules.pushforwardCongr₂ _ ?_ ?_
  · exact NatIso.ofComponents
      (fun U => eqToIso (nativeOpenSquare_image_preimage p q f g h U).symm)
      (by intro U V i; apply Subsingleton.elim)
  · ext U x
    exact congr($(nativeOpenSquare_ringMap p q f g h U.unop) x)

/-- The whole forward map is the literal restriction along the proved open equality. -/
theorem nativeOpenSquare_restrictPushforwardIso_hom_app {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) (M : Y.Modules) (U : X.Opens) :
    ((nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M).app U =
      M.presheaf.map (eqToHom (nativeOpenSquare_image_preimage p q f g h U).symm).op := rfl

/-- The whole inverse uses the inverse open-equality transport. -/
theorem nativeOpenSquare_restrictPushforwardIso_inv_app {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) (M : Y.Modules) (U : X.Opens) :
    ((nativeOpenSquare_restrictPushforwardIso p q f g h).inv.app M).app U =
      M.presheaf.map (eqToHom (nativeOpenSquare_image_preimage p q f g h U)).op := rfl

/-- Scheme pullback/pushforward base change on an open cartesian square. -/
def nativeOpenSquare_pullbackPushforwardIso {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) :
    Scheme.Modules.pushforward g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback q ⋙ Scheme.Modules.pushforward p :=
  Functor.isoWhiskerLeft (Scheme.Modules.pushforward g)
      (Scheme.Modules.restrictFunctorIsoPullback f).symm ≪≫
    nativeOpenSquare_restrictPushforwardIso p q f g h ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback q)
      (Scheme.Modules.pushforward p)

/-- The restriction square retains the Scheme equality transport. -/
def nativeOpenSquare_restrictionSquareIso {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) :
    Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.restrictFunctor p ≅
      Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.restrictFunctor q :=
  (Scheme.Modules.restrictFunctorComp p f).symm ≪≫
    Scheme.Modules.restrictFunctorCongr h.w ≪≫
    Scheme.Modules.restrictFunctorComp q g

/-- Restriction acts on every whole sheaf arrow by the image-open component. -/
theorem nativeRestriction_map_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (a : M ⟶ N) (U : X.Opens) :
    ((Scheme.Modules.restrictFunctor f).map a).app U = a.app (f ''ᵁ U) := rfl

/-- The restriction square has the image-open transport. -/
theorem nativeOpenSquare_restrictionSquareIso_hom_app {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Z.Modules) (U : W.Opens) :
    ((nativeOpenSquare_restrictionSquareIso p q f g h).hom.app M).app U =
      M.presheaf.map (eqToHom (show g ''ᵁ (q ''ᵁ U) = f ''ᵁ (p ''ᵁ U) by
        rw [← Scheme.Hom.comp_image, ← Scheme.Hom.comp_image]
        apply TopologicalSpace.Opens.ext
        exact congrArg (fun a : W ⟶ Z => Set.image a U) h.w.symm)).op := by
  simp only [nativeOpenSquare_restrictionSquareIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app]
  change M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _ = M.presheaf.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1

/-- The base-change Iso has the exact restriction-adjunction counit equation. -/
theorem nativeOpenSquare_restrictPushforwardIso_counit {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (Scheme.Modules.restrictFunctor p).map
        ((nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M) ≫
      (Scheme.Modules.restrictAdjunction p).counit.app
        ((Scheme.Modules.restrictFunctor q).obj M) =
    (nativeOpenSquare_restrictionSquareIso p q f g h).hom.app
        ((Scheme.Modules.pushforward g).obj M) ≫
      (Scheme.Modules.restrictFunctor q).map
        ((Scheme.Modules.restrictAdjunction g).counit.app M) := by
  ext U x
  change (((Scheme.Modules.restrictFunctor p).map
      ((nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M) ≫
      (Scheme.Modules.restrictAdjunction p).counit.app
        ((Scheme.Modules.restrictFunctor q).obj M)).app U) x =
    (((nativeOpenSquare_restrictionSquareIso p q f g h).hom.app
        ((Scheme.Modules.pushforward g).obj M) ≫
      (Scheme.Modules.restrictFunctor q).map
        ((Scheme.Modules.restrictAdjunction g).counit.app M)).app U) x
  simp only [Scheme.Modules.Hom.comp_app, nativeRestriction_map_app,
    nativeOpenSquare_restrictPushforwardIso_hom_app,
    Scheme.Modules.restrictAdjunction_counit_app_app,
    nativeOpenSquare_restrictionSquareIso_hom_app]
  change (M.presheaf.map _ ≫ M.presheaf.map _) x =
    (M.presheaf.map _ ≫ M.presheaf.map _) x
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 2

/-- The same forward base-change arrow is the exact restriction-adjoint transpose. -/
theorem nativeOpenSquare_restrictPushforwardIso_mate {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (Scheme.Modules.restrictAdjunction p).homEquiv _ _
      ((nativeOpenSquare_restrictionSquareIso p q f g h).hom.app
          ((Scheme.Modules.pushforward g).obj M) ≫
        (Scheme.Modules.restrictFunctor q).map
          ((Scheme.Modules.restrictAdjunction g).counit.app M)) =
      (nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M := by
  apply ((Scheme.Modules.restrictAdjunction p).homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact (nativeOpenSquare_restrictPushforwardIso_counit p q f g h M).symm

/-- The pullback comparison uses EXACTLY both existing adjoint-uniqueness maps. -/
theorem nativeOpenSquare_pullbackPushforwardIso_hom {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (nativeOpenSquare_pullbackPushforwardIso p q f g h).hom.app M =
      (Scheme.Modules.restrictFunctorIsoPullback f).inv.app
          ((Scheme.Modules.pushforward g).obj M) ≫
        (nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M ≫
        (Scheme.Modules.pushforward p).map
          ((Scheme.Modules.restrictFunctorIsoPullback q).hom.app M) := rfl

/-- The inverse retains the reverse adjoint-uniqueness maps and old inverse transport. -/
theorem nativeOpenSquare_pullbackPushforwardIso_inv {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (nativeOpenSquare_pullbackPushforwardIso p q f g h).inv.app M =
      (Scheme.Modules.pushforward p).map
          ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M) ≫
        (nativeOpenSquare_restrictPushforwardIso p q f g h).inv.app M ≫
        (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
          ((Scheme.Modules.pushforward g).obj M) := rfl

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The exact old chart overlap is the underlying Scheme cartesian square. -/
theorem atlasOverlapSquare (b c : Basis (I ⊕ J) k V) :
    IsPullback (overlapInclusion (basisMatrix b c)).left
      (overlapSender (basisMatrix b c)).left (basisGluedChart b) (basisGluedChart c) :=
  (basisGluedChartOver_isPullback b c).map (Over.forget _)

/-- Every whole sheaf on the same old second chart admits the open base change. -/
def atlasOverlapOpenBaseChangeIso (b c : Basis (I ⊕ J) k V) :
    Scheme.Modules.pushforward (basisGluedChart c) ⋙
        Scheme.Modules.pullback (basisGluedChart b) ≅
      Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left ⋙
        Scheme.Modules.pushforward (overlapInclusion (basisMatrix b c)).left := by
  letI := basisGluedChart_open b
  letI := basisOverlapSender_open b c
  exact nativeOpenSquare_pullbackPushforwardIso _ _ _ _ (atlasOverlapSquare b c)

/-- The comparison on the same entire quotient sheaf is an Iso, with no zero premise. -/
def atlasOverlapQuotientBaseChangeIso (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        ((Scheme.Modules.pushforward (basisGluedChart c)).obj
          (chartQuotientSheaf (k := k) (I := I) (J := J))) ≅
      (Scheme.Modules.pushforward (overlapInclusion (basisMatrix b c)).left).obj
        ((Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).obj
          (chartQuotientSheaf (k := k) (I := I) (J := J))) :=
  (atlasOverlapOpenBaseChangeIso b c).app _

end LocalDensityMass.SubspaceGraphChart
