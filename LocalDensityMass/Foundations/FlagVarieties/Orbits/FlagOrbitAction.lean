import LocalDensityMass.Foundations.FlagVarieties.Families.FlagProper
import LocalDensityMass.Foundations.Representations.QuotientLeftAction
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagRationalFixedness

/-! The whole regular action on each same orbit, descended through its
affine faithfully flat projection. No global test lift is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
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
open SubspaceGraphChart
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))




/-- Multiplication in same H gives the whole ambient flag action. -/
theorem quotientFieldFlagOrbitMap_action
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (g h : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) :
    (g*h) ≫ (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) = lift (g ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K)) (h ≫ (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)) ≫ (L.quotientFieldFiniteFlagTransform D m hm K s false) := by
  simpa only [quotientFieldFlagClosedOrbitMap,comp_lift,← Category.assoc,
    MonObj.mul_comp,comp_toUnit] using
    L.quotientFieldFiniteFlagTransform_mul D m hm K s T (g ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K)) (h ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K))
      (toUnit T ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q)

/-- The pulled-back sender retains its whole ambient inclusion triangle. -/
theorem quotientFieldFlagOrbitSender_inclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    QuotientLeftAction.sender ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) =
      lift (pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))) ≫ fst (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K))
        (pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))) ≫ snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q)) ≫ (L.quotientFieldFiniteFlagTransform D m hm K s false) := by
  rw [QuotientLeftAction.sender,Category.assoc,
    L.quotientFieldFlagOrbitProjection_inclusion D m hm K s bs q]
  rw [QuotientLeftAction.multiply,L.quotientFieldFlagOrbitMap_action D m hm K s bs q]
  rw [← L.quotientFieldFlagOrbitProjection_inclusion D m hm K s bs q,
    ← Category.assoc,pullback.condition,Category.assoc]
  simp only [Category.assoc]

/-- Affine faithfully flat descent constructs a UNIQUE whole orbit action.
The compatible receiver is after the immersion. -/
theorem quotientFieldFlagOrbitAction_exists_unique
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃! a : (L.quotientFieldAmbientConnectedObject D m hm K) ⊗ (L.quotientFieldFlagOrbitScheme D m hm K s bs q) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q),
      pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))) ≫ a = QuotientLeftAction.sender ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) := by
  have hc := L.quotientFieldFlagOrbitProjection_baseChange D m hm K s bs q (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)))
  letI := hc.1
  letI := hc.2.1
  letI := hc.2.2.1
  apply AffineCoverMorphismDescent.exists_unique_factor
  intro T a b hab
  apply L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q
  simp only [Category.assoc,L.quotientFieldFlagOrbitSender_inclusion D m hm K s bs q,
    comp_lift_assoc]
  simp only [← Category.assoc]
  rw [hab]

/-- Whole regular action of same H on the same orbit Scheme. -/
def quotientFieldFlagOrbitAction
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) : (L.quotientFieldAmbientConnectedObject D m hm K) ⊗ (L.quotientFieldFlagOrbitScheme D m hm K s bs q) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q) :=
  (L.quotientFieldFlagOrbitAction_exists_unique D m hm K s bs q).choose

/-- The entire descent triangle, without any arbitrary-test lift premise. -/
theorem quotientFieldFlagOrbitAction_triangle
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))) ≫
      L.quotientFieldFlagOrbitAction D m hm K s bs q = QuotientLeftAction.sender ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) :=
  (L.quotientFieldFlagOrbitAction_exists_unique D m hm K s bs q).choose_spec.1

/-- Same orbit projection is equivariant on every Scheme test. -/
theorem quotientFieldFlagOrbitAction_equivariant_tests
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (g h : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) :
    lift g (h ≫ (L.quotientFieldFlagOrbitProjection D m hm K s bs q)) ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q = (g*h) ≫ (L.quotientFieldFlagOrbitProjection D m hm K s bs q) :=
  QuotientLeftAction.equivariant_tests ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) _
    (L.quotientFieldFlagOrbitAction_triangle D m hm K s bs q) g h

/-- Every receiver cover is epi. This asserts no global section. -/
theorem quotientFieldFlagOrbitAction_cover_epi
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    Epi (pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) x) := by
  letI := (L.quotientFieldFlagOrbitProjection_baseChange_effectiveEpi D m hm K s bs q x).1
  infer_instance

/-- The whole unit law holds on nonreduced and empty Scheme tests too. -/
theorem quotientFieldFlagOrbitAction_one
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift (1 : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q = x :=
  QuotientLeftAction.one ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) _
    (L.quotientFieldFlagOrbitAction_equivariant_tests D m hm K s bs q)
    (L.quotientFieldFlagOrbitAction_cover_epi D m hm K s bs q) T x

/-- The whole multiplication law holds on every Scheme test. -/
theorem quotientFieldFlagOrbitAction_mul
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (g h : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift (g*h) x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q =
      lift g (lift h x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q) ≫
        L.quotientFieldFlagOrbitAction D m hm K s bs q :=
  QuotientLeftAction.mul ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) _
    (L.quotientFieldFlagOrbitAction_equivariant_tests D m hm K s bs q)
    (L.quotientFieldFlagOrbitAction_cover_epi D m hm K s bs q) T g h x

/-- Both inverse cancellation laws use the same regular action. -/
theorem quotientFieldFlagOrbitAction_inverse
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift g⁻¹ (lift g x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitAction D m hm K s bs q = x ∧
    lift g (lift g⁻¹ x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitAction D m hm K s bs q = x :=
  QuotientLeftAction.inverse ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) _
    (L.quotientFieldFlagOrbitAction_equivariant_tests D m hm K s bs q)
    (L.quotientFieldFlagOrbitAction_cover_epi D m hm K s bs q) T g x

/-- Unit diagram for the same whole action. -/
theorem quotientFieldFlagOrbitAction_unitor
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (η[(L.quotientFieldAmbientConnectedObject D m hm K)] ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q = (λ_ ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))).hom :=
  RepresentationProjectiveCharts.cartesianAction_unit_diagram _ _ _
    (L.quotientFieldFlagOrbitAction_one D m hm K s bs q _ (𝟙 _))

/-- Associator diagram for the same whole action. -/
theorem quotientFieldFlagOrbitAction_associator
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (μ[(L.quotientFieldAmbientConnectedObject D m hm K)] ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q =
      (α_ (L.quotientFieldAmbientConnectedObject D m hm K) (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q))).hom ≫ ((L.quotientFieldAmbientConnectedObject D m hm K) ◁ L.quotientFieldFlagOrbitAction D m hm K s bs q) ≫
        L.quotientFieldFlagOrbitAction D m hm K s bs q :=
  RepresentationProjectiveCharts.cartesianAction_associator_diagram _ _ _
    (L.quotientFieldFlagOrbitAction_mul D m hm K s bs q)

/-- The whole orbit inclusion is equivariant for the flag action. -/
theorem quotientFieldFlagOrbitAction_inclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagOrbitAction D m hm K s bs q ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) =
      lift (fst (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q)) ≫ (L.quotientFieldFiniteFlagTransform D m hm K s false) := by
  let e := pullback.snd ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)))
  letI := L.quotientFieldFlagOrbitAction_cover_epi D m hm K s bs q _ (snd (L.quotientFieldAmbientConnectedObject D m hm K) ((L.quotientFieldFlagOrbitScheme D m hm K s bs q)))
  apply (cancel_epi e).mp
  rw [← Category.assoc,L.quotientFieldFlagOrbitAction_triangle D m hm K s bs q,
    L.quotientFieldFlagOrbitSender_inclusion D m hm K s bs q]
  simp only [← Category.assoc,comp_lift]
  rfl

/-- The regular action has the multiplication square. -/
theorem quotientFieldFlagOrbitAction_source
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ((L.quotientFieldAmbientConnectedObject D m hm K) ◁ (L.quotientFieldFlagOrbitProjection D m hm K s bs q)) ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q = μ[(L.quotientFieldAmbientConnectedObject D m hm K)] ≫ (L.quotientFieldFlagOrbitProjection D m hm K s bs q) :=
  QuotientLeftAction.equivariant_diagram ((L.quotientFieldFlagOrbitProjection D m hm K s bs q)) _
    (L.quotientFieldFlagOrbitAction_equivariant_tests D m hm K s bs q)

/-- Whole naturality under every change of Scheme test. -/
theorem quotientFieldFlagOrbitAction_natural
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {T U : Over (NaiveOrthogonal.Base (A := K))} (b : U ⟶ T) (g : T ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    b ≫ (lift g x ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q) =
      lift (b ≫ g) (b ≫ x) ≫ L.quotientFieldFlagOrbitAction D m hm K s bs q :=
  QuotientLeftAction.natural _ b g x


/-- Rational tests recover the same class operator, at any orbit point. -/
theorem quotientFieldFlagOrbitAction_class
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (g : SpecPoint ⟶ (L.quotientFieldAmbientConnectedObject D m hm K)) (x : SpecPoint ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    (lift g x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) =
      (L.quotientFieldFlagClassEquiv D m hm K s bs) (L.quotientFieldFlagClassTransform D m hm K s bs false (g ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K))
        ((L.quotientFieldFlagClassEquiv D m hm K s bs).symm (x ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q)))) := by
  rw [Category.assoc,L.quotientFieldFlagOrbitAction_inclusion D m hm K s bs q,
    comp_lift_assoc,lift_fst_assoc,lift_snd_assoc]
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    Equiv.apply_symm_apply]

/-- Represented orbit membership gives a UNIQUE rational point of same O. -/
theorem quotientFieldFlagOrbitPoint_exists_unique
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (r : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hr : (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      Set.range ((L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)).left) :
    ∃! x : SpecPoint ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q), x ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) = (L.quotientFieldFlagClassEquiv D m hm K s bs) r := by
  obtain ⟨g,hg⟩ := (L.quotientFieldFlagClosedOrbitMap_image_iff_class
    D m hm K s bs false q r).mp hr
  have ht : (g ≫ (L.quotientFieldFlagOrbitProjection D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) = (L.quotientFieldFlagClassEquiv D m hm K s bs) r := by
    rw [Category.assoc,L.quotientFieldFlagOrbitProjection_inclusion D m hm K s bs q,
      L.quotientFieldFlagClosedOrbitMap_tests D m hm K s bs,hg]
  exact ⟨g ≫ (L.quotientFieldFlagOrbitProjection D m hm K s bs q),ht,fun x hx =>
    L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q x _ (hx.trans ht.symm)⟩

/-- The same chosen Borel acts by a whole regular map on same O. -/
def quotientFieldBorelFlagOrbitAction
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) : (L.quotientFieldBorel D m hm K).object ⊗ (L.quotientFieldFlagOrbitScheme D m hm K s bs q) ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q) := ((L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)

/-- Every Scheme test sees the chosen-Borel inclusion. -/
theorem quotientFieldBorelFlagOrbitAction_tests
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (T : Over (NaiveOrthogonal.Base (A := K)))
    (g : T ⟶ (L.quotientFieldBorel D m hm K).object) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift g x ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) = lift (g ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion) x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q) := by
  let c : (L.quotientFieldBorel D m hm K).object ⟶ (L.quotientFieldAmbientConnectedObject D m hm K) := (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  change lift g x ≫ ((c ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)) = lift (g ≫ c) x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)
  rw [← Category.assoc,lift_whiskerRight]

/-- Whole unit for the same Borel, without a premise on the test Scheme. -/
theorem quotientFieldBorelFlagOrbitAction_one
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift (1 : T ⟶ (L.quotientFieldBorel D m hm K).object) x ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) = x := by
  let c : (L.quotientFieldBorel D m hm K).object ⟶ (L.quotientFieldAmbientConnectedObject D m hm K) := (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  letI : IsMonHom c := (L.quotientFieldBorelInAmbientConnected D m hm K).group_hom
  rw [L.quotientFieldBorelFlagOrbitAction_tests D m hm K s bs q]
  change lift ((1 : T ⟶ (L.quotientFieldBorel D m hm K).object) ≫ c) x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q) = x
  rw [MonObj.one_comp]
  exact L.quotientFieldFlagOrbitAction_one D m hm K s bs q T x

/-- Whole multiplication for that same Borel and same orbit. -/
theorem quotientFieldBorelFlagOrbitAction_mul
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (T : Over (NaiveOrthogonal.Base (A := K)))
    (g h : T ⟶ (L.quotientFieldBorel D m hm K).object) (x : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    lift (g*h) x ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) = lift g (lift h x ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q)) ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) := by
  let c : (L.quotientFieldBorel D m hm K).object ⟶ (L.quotientFieldAmbientConnectedObject D m hm K) := (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  letI : IsMonHom c := (L.quotientFieldBorelInAmbientConnected D m hm K).group_hom
  simp only [L.quotientFieldBorelFlagOrbitAction_tests D m hm K s bs q]
  change lift ((g*h) ≫ c) x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q) =
    lift (g ≫ c) (lift (h ≫ c) x ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)) ≫ (L.quotientFieldFlagOrbitAction D m hm K s bs q)
  rw [MonObj.mul_comp]
  exact L.quotientFieldFlagOrbitAction_mul D m hm K s bs q T _ _ x

/-- Unit and associator diagrams for same chosen Borel on same O. -/
theorem quotientFieldBorelFlagOrbitAction_laws
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) : (η[(L.quotientFieldBorel D m hm K).object] ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) = (λ_ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)).hom ∧
    (μ[(L.quotientFieldBorel D m hm K).object] ▷ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) =
      (α_ (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).object (L.quotientFieldFlagOrbitScheme D m hm K s bs q)).hom ≫ ((L.quotientFieldBorel D m hm K).object ◁ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q)) ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) :=
  ⟨RepresentationProjectiveCharts.cartesianAction_unit_diagram _ _ _
      (L.quotientFieldBorelFlagOrbitAction_one D m hm K s bs q _ (𝟙 _)),
    RepresentationProjectiveCharts.cartesianAction_associator_diagram _ _ _
      (L.quotientFieldBorelFlagOrbitAction_mul D m hm K s bs q)⟩

/-- Rational fixedness for the regular action is the OLD closed-point condition. -/
theorem quotientFieldBorelFlagOrbitAction_fixed_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (x : SpecPoint ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q)) :
    (∀ b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object, lift b x ≫ (L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) = x) ↔
    ∀ b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
      L.quotientFieldFlagClosedTransform D m hm K s bs false (b ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion)
        ((L.quotientFieldFlagClosedPointEquiv D m hm K s bs) ((L.quotientFieldFlagClassEquiv D m hm K s bs).symm (x ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q)))) = (L.quotientFieldFlagClosedPointEquiv D m hm K s bs) ((L.quotientFieldFlagClassEquiv D m hm K s bs).symm (x ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q))) := by
  constructor
  · intro h b
    rw [L.quotientFieldFlagClosedTransform_class D m hm K s bs]
    apply congrArg (L.quotientFieldFlagClosedPointEquiv D m hm K s bs)
    apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
    have he := congrArg (fun y => y ≫ (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q)) (h b)
    rw [L.quotientFieldBorelFlagOrbitAction_tests D m hm K s bs q,
      L.quotientFieldFlagOrbitAction_class D m hm K s bs q] at he
    simpa only [Equiv.apply_symm_apply] using he
  · intro h b
    apply L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q
    rw [L.quotientFieldBorelFlagOrbitAction_tests D m hm K s bs q,
      L.quotientFieldFlagOrbitAction_class D m hm K s bs q]
    have he := h b
    rw [L.quotientFieldFlagClosedTransform_class D m hm K s bs] at he
    rw [(L.quotientFieldFlagClosedPointEquiv D m hm K s bs).injective he,Equiv.apply_symm_apply]

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Same chosen Borel has a whole regular action on the proper maximum orbit.
Properness, the two action laws and the inclusion are internal. -/
theorem quotientFieldBorelProfileFlagMaximumOrbit_regular_action :
    let q := L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0
    let O := L.quotientFieldFlagOrbitScheme D m hm K _ bs0 q
    let a := L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0 q
    IsProper O.hom ∧
      ((η[(L.quotientFieldBorel D m hm K).object] ▷ O) ≫ a = (λ_ O).hom ∧
       (μ[(L.quotientFieldBorel D m hm K).object] ▷ O) ≫ a = (α_ (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).object O).hom ≫ ((L.quotientFieldBorel D m hm K).object ◁ a) ≫ a) ∧
      a ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0 q =
        lift (fst (L.quotientFieldBorel D m hm K).object O ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫ (L.quotientFieldAmbientConnectedInclusion D m hm K))
          (snd (L.quotientFieldBorel D m hm K).object O ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0 q) ≫
            L.quotientFieldFiniteFlagTransform D m hm K _ false := by
  dsimp only
  refine ⟨L.quotientFieldBorelProfileFlagMaximumOrbit_proper D m hm K bs0,
    L.quotientFieldBorelFlagOrbitAction_laws D m hm K _ bs0 _,?_⟩
  have he := L.quotientFieldBorelFlagOrbitAction_tests D m hm K _ bs0
    (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) _ (fst _ _) (snd _ _)
  rw [lift_fst_snd,Category.id_comp] at he
  rw [he,Category.assoc,L.quotientFieldFlagOrbitAction_inclusion D m hm K _ bs0 _]
  simp only [comp_lift_assoc,lift_fst_assoc,lift_snd_assoc]
  apply congrArg (fun t => lift t (snd _ _ ≫
    L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)) ≫
        L.quotientFieldFiniteFlagTransform D m hm K _ false)
  exact Category.assoc _ _ _

/-- A rational fixed point for that same regular action discharges the previous
chosen-Borel application. Fixed-point existence remains the explicit premise hfp. -/
theorem quotientFieldBorelFlag_bound_and_closed_of_regular_fixed_maximum
    (x : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0))
    (hfp : ∀ b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
      lift b x ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) = x) :
    (∀ r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) ∧
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left) := by
  let q := L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0 q
  let e := L.quotientFieldFlagClassEquiv D m hm K _ bs0 (X := SpecPoint)
  let r := e.symm (x ≫ i)
  have hr : (L.quotientFieldFlagClosedPointEquiv D m hm K _ bs0 r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false q).left := by
    rw [L.quotientFieldFlagClosedPointEquiv_value D m hm K _ bs0]
    have he : e r = x ≫ i := e.apply_symm_apply _
    rw [he]
    rw [← L.quotientFieldFlagOrbitScheme_range D m hm K _ bs0 q]
    exact ⟨x.left (IsLocalRing.closedPoint K),rfl⟩
  exact L.quotientFieldBorelFlag_bound_and_closed_of_rational_fixed_maximum D m hm K bs0 r hr
    ((L.quotientFieldBorelFlagOrbitAction_fixed_iff D m hm K _ bs0 q x).mp hfp)

end LocalDensityMass.BasedLattice
