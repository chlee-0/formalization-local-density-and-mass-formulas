import LocalDensityMass.Foundations.FiniteGroups.FiniteIncidenceLocus
import LocalDensityMass.Foundations.FlagVarieties.Families.IncidenceAction

/-! Finite whole flag incidence in same varying-rank graph schemes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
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


variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
attribute [local instance] quotientFieldGlobalIncidenceInclusion_mono

/-- Same graph object at EACH old list stage, with its rank. -/
abbrev quotientFieldFiniteFlagGraph (i : Fin s.length) :=
  SubspaceGraphChart.basisGluedOver (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (I := Fin (Module.finrank K (s.get i)))
    (J := Fin (Module.finrank K (SubspaceGraphChart.complement (s.get i))))

/-- Finite product; empty and zero-rank lists are retained. -/
abbrev quotientFieldFiniteFlagAmbient := ∏ᶜ (L.quotientFieldFiniteFlagGraph D m hm K s)

/-- All ordered pairs of list positions, including the diagonal. -/
abbrev quotientFieldFiniteFlagPair := {p : Fin s.length × Fin s.length // p.1 ≤ p.2}

abbrev quotientFieldFiniteFlagPairAmbient (ij : L.quotientFieldFiniteFlagPair D m hm K s) :=
  L.quotientFieldGlobalIncidenceAmbient D m hm K (s.get ij.val.1) (s.get ij.val.2)

abbrev quotientFieldFiniteFlagPairObject (ij : L.quotientFieldFiniteFlagPair D m hm K s) :=
  L.quotientFieldGlobalIncidenceOver D m hm K (s.get ij.val.1) (s.get ij.val.2)

def quotientFieldFiniteFlagPairInclusion (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFiniteFlagPairObject D m hm K s ij ⟶
      L.quotientFieldFiniteFlagPairAmbient D m hm K s ij :=
  L.quotientFieldGlobalIncidenceInclusion D m hm K _ _

def quotientFieldFiniteFlagEvaluation (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFiniteFlagAmbient D m hm K s ⟶
      L.quotientFieldFiniteFlagPairAmbient D m hm K s ij :=
  lift (CategoryTheory.Limits.Pi.π _ ij.val.1) (CategoryTheory.Limits.Pi.π _ ij.val.2)

/-- Whole closed finite incidence, not a flag-variety certificate. -/
abbrev quotientFieldFiniteFlagSpace :=
  FiniteIncidenceLocus.object (L.quotientFieldFiniteFlagAmbient D m hm K s)
    (L.quotientFieldFiniteFlagPairAmbient D m hm K s)
    (L.quotientFieldFiniteFlagPairObject D m hm K s)
    (L.quotientFieldFiniteFlagPairInclusion D m hm K s)
    (L.quotientFieldFiniteFlagEvaluation D m hm K s)

def quotientFieldFiniteFlagInclusion : L.quotientFieldFiniteFlagSpace D m hm K s ⟶
    L.quotientFieldFiniteFlagAmbient D m hm K s := FiniteIncidenceLocus.inclusion _ _ _ _ _

theorem quotientFieldFiniteFlagInclusion_closed :
    IsClosedImmersion (L.quotientFieldFiniteFlagInclusion D m hm K s).left :=
  FiniteIncidenceLocus.inclusion_closed _ _ _ _ _ (fun ij => L.quotientFieldGlobalIncidenceInclusion_closed D m hm K _ _)

theorem quotientFieldFiniteFlagInclusion_mono :
    Mono (L.quotientFieldFiniteFlagInclusion D m hm K s) := by
  letI (ij : L.quotientFieldFiniteFlagPair D m hm K s) : Mono
      (L.quotientFieldFiniteFlagPairInclusion D m hm K s ij) :=
    L.quotientFieldGlobalIncidenceInclusion_mono D m hm K _ _
  exact FiniteIncidenceLocus.inclusion_mono _ _ _ _ _

/-- Whole map to EACH pair-incidence object. -/
def quotientFieldFiniteFlagToPair (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFiniteFlagSpace D m hm K s ⟶
      L.quotientFieldFiniteFlagPairObject D m hm K s ij := FiniteIncidenceLocus.piece _ _ _ _ _ ij

theorem quotientFieldFiniteFlagToPair_triangle (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFiniteFlagToPair D m hm K s ij ≫ L.quotientFieldFiniteFlagPairInclusion D m hm K s ij =
      L.quotientFieldFiniteFlagInclusion D m hm K s ≫ L.quotientFieldFiniteFlagEvaluation D m hm K s ij :=
  FiniteIncidenceLocus.piece_triangle _ _ _ _ _ ij

/-- Every Scheme UNIQUE whole flag lift iff all whole pair incidences lift. -/
theorem quotientFieldFiniteFlag_lift_iff (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s) :
    (∃! q : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      q ≫ L.quotientFieldFiniteFlagInclusion D m hm K s = x) ↔
    ∀ ij, ∃! q : X ⟶ L.quotientFieldFiniteFlagPairObject D m hm K s ij,
      q ≫ L.quotientFieldFiniteFlagPairInclusion D m hm K s ij =
        x ≫ L.quotientFieldFiniteFlagEvaluation D m hm K s ij := by
  letI (ij : L.quotientFieldFiniteFlagPair D m hm K s) : Mono
      (L.quotientFieldFiniteFlagPairInclusion D m hm K s ij) :=
    L.quotientFieldGlobalIncidenceInclusion_mono D m hm K _ _
  exact FiniteIncidenceLocus.lift_iff _ _ _ _ _ X x

/-- Same old stage projection of the finite flag space. -/
def quotientFieldFiniteFlagProjection (i : Fin s.length) :
    L.quotientFieldFiniteFlagSpace D m hm K s ⟶ L.quotientFieldFiniteFlagGraph D m hm K s i :=
  L.quotientFieldFiniteFlagInclusion D m hm K s ≫ CategoryTheory.Limits.Pi.π _ i
attribute [local instance] quotientFieldFiniteFlagInclusion_mono

/-- EACH pair incidence retains both exact stage projections. -/
theorem quotientFieldFiniteFlagToPair_components
    (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFiniteFlagToPair D m hm K s ij ≫
      L.quotientFieldFiniteFlagPairInclusion D m hm K s ij ≫ fst _ _ =
      L.quotientFieldFiniteFlagProjection D m hm K s ij.val.1 ∧
    L.quotientFieldFiniteFlagToPair D m hm K s ij ≫
      L.quotientFieldFiniteFlagPairInclusion D m hm K s ij ≫ snd _ _ =
      L.quotientFieldFiniteFlagProjection D m hm K s ij.val.2 := by
  have h := L.quotientFieldFiniteFlagToPair_triangle D m hm K s ij
  constructor
  · simpa only [quotientFieldFiniteFlagEvaluation,quotientFieldFiniteFlagProjection,
      Category.assoc,lift_fst] using congrArg (fun f => f ≫ fst _ _) h
  · simpa only [quotientFieldFiniteFlagEvaluation,quotientFieldFiniteFlagProjection,
      Category.assoc,lift_snd] using congrArg (fun f => f ≫ snd _ _) h

/-- Simultaneous same regular graph maps on the finite product. -/
def quotientFieldFiniteFlagAmbientTransform (d : Bool) :
    (L.quotientFieldIncidenceGroup D m hm K) ⊗ L.quotientFieldFiniteFlagAmbient D m hm K s ⟶
      L.quotientFieldFiniteFlagAmbient D m hm K s :=
  CategoryTheory.Limits.Pi.lift (fun i => lift (fst _ _) (snd _ _ ≫ CategoryTheory.Limits.Pi.π _ i) ≫
    L.quotientFieldGraphGlobalTransform D m hm K (s.get i) d)

/-- Every Scheme has the exact old entire graph value at every stage. -/
theorem quotientFieldFiniteFlagAmbientTransform_component (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s) (i : Fin s.length) :
    lift g v ≫ L.quotientFieldFiniteFlagAmbientTransform D m hm K s d ≫ CategoryTheory.Limits.Pi.π _ i =
      lift g (v ≫ CategoryTheory.Limits.Pi.π _ i) ≫
        L.quotientFieldGraphGlobalTransform D m hm K (s.get i) d := by
  rw [quotientFieldFiniteFlagAmbientTransform,CategoryTheory.Limits.Pi.lift_comp_π]
  simp only [comp_lift,← Category.assoc,lift_fst,lift_snd]

/-- Same both operators give UNIQUE whole lifts on every finite-flag Scheme test. -/
theorem quotientFieldFiniteFlag_factor (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃! q : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      q ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
        lift g (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
          L.quotientFieldFiniteFlagAmbientTransform D m hm K s d := by
  apply (L.quotientFieldFiniteFlag_lift_iff D m hm K s X _).mpr
  intro ij
  let q := lift g (z ≫ L.quotientFieldFiniteFlagToPair D m hm K s ij) ≫
    L.quotientFieldIncidenceTransform D m hm K (s.get ij.val.1) (s.get ij.val.2) d
  have hq : q ≫ L.quotientFieldFiniteFlagPairInclusion D m hm K s ij =
      (lift g (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
        L.quotientFieldFiniteFlagAmbientTransform D m hm K s d) ≫
        L.quotientFieldFiniteFlagEvaluation D m hm K s ij := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,quotientFieldFiniteFlagEvaluation,lift_fst]
      have h := (L.quotientFieldIncidenceTransform_components D m hm K
        (s.get ij.val.1) (s.get ij.val.2) d X g
        (z ≫ L.quotientFieldFiniteFlagToPair D m hm K s ij)).1
      change q ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K _ _ ≫ fst _ _ = _
      simp only [q,Category.assoc] at h ⊢
      rw [h,L.quotientFieldFiniteFlagAmbientTransform_component]
      have hc : L.quotientFieldFiniteFlagToPair D m hm K s ij ≫
          L.quotientFieldGlobalIncidenceInclusion D m hm K _ _ ≫ fst _ _ =
          L.quotientFieldFiniteFlagProjection D m hm K s ij.val.1 :=
        (L.quotientFieldFiniteFlagToPair_components D m hm K s ij).1
      simp only [Category.assoc,hc,quotientFieldFiniteFlagProjection]
    · simp only [Category.assoc,quotientFieldFiniteFlagEvaluation,lift_snd]
      have h := (L.quotientFieldIncidenceTransform_components D m hm K
        (s.get ij.val.1) (s.get ij.val.2) d X g
        (z ≫ L.quotientFieldFiniteFlagToPair D m hm K s ij)).2
      change q ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K _ _ ≫ snd _ _ = _
      simp only [q,Category.assoc] at h ⊢
      rw [h,L.quotientFieldFiniteFlagAmbientTransform_component]
      have hc : L.quotientFieldFiniteFlagToPair D m hm K s ij ≫
          L.quotientFieldGlobalIncidenceInclusion D m hm K _ _ ≫ snd _ _ =
          L.quotientFieldFiniteFlagProjection D m hm K s ij.val.2 :=
        (L.quotientFieldFiniteFlagToPair_components D m hm K s ij).2
      simp only [Category.assoc,hc,quotientFieldFiniteFlagProjection]
  letI : Mono (L.quotientFieldFiniteFlagPairInclusion D m hm K s ij) :=
    L.quotientFieldGlobalIncidenceInclusion_mono D m hm K _ _
  exact ⟨q,hq,fun t ht => (cancel_mono
    (L.quotientFieldFiniteFlagPairInclusion D m hm K s ij)).mp (ht.trans hq.symm)⟩

/-- Same group times same whole finite flag incidence. -/
abbrev quotientFieldFiniteFlagParameter :=
  (L.quotientFieldIncidenceGroup D m hm K) ⊗ L.quotientFieldFiniteFlagSpace D m hm K s

/-- Whole regular restriction for both OLD operators. -/
def quotientFieldFiniteFlagTransform (d : Bool) :
    L.quotientFieldFiniteFlagParameter D m hm K s ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  (L.quotientFieldFiniteFlag_factor D m hm K s d _ (fst _ _) (snd _ _)).choose

theorem quotientFieldFiniteFlagTransform_triangle (d : Bool) :
    L.quotientFieldFiniteFlagTransform D m hm K s d ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
      lift (fst _ _) (snd _ _ ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
        L.quotientFieldFiniteFlagAmbientTransform D m hm K s d :=
  (L.quotientFieldFiniteFlag_factor D m hm K s d _ (fst _ _) (snd _ _)).choose_spec.1

/-- Every Scheme exact OLD whole stage values under both regular finite-flag maps. -/
theorem quotientFieldFiniteFlagTransform_component (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) (i : Fin s.length) :
    lift g z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d ≫
      L.quotientFieldFiniteFlagProjection D m hm K s i =
      lift g (z ≫ L.quotientFieldFiniteFlagProjection D m hm K s i) ≫
        L.quotientFieldGraphGlobalTransform D m hm K (s.get i) d := by
  have hp : lift g z ≫ lift (fst _ _) (snd _ _ ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) =
      lift g (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) := by
    simp only [comp_lift,← Category.assoc,lift_fst,lift_snd]
  have he : (lift g z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d) ≫
      L.quotientFieldFiniteFlagInclusion D m hm K s =
      lift g (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
        L.quotientFieldFiniteFlagAmbientTransform D m hm K s d := by
    rw [Category.assoc,L.quotientFieldFiniteFlagTransform_triangle,
      ← Category.assoc,hp]
  have h := congrArg (fun f => f ≫ CategoryTheory.Limits.Pi.π _ i) he
  simpa only [Category.assoc,quotientFieldFiniteFlagProjection,
    L.quotientFieldFiniteFlagAmbientTransform_component] using h
/-- Whole finite-flag morphisms are detected by all graph projections. -/
theorem quotientFieldFiniteFlag_hom_ext
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (a b : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s)
    (h : ∀ i, a ≫ L.quotientFieldFiniteFlagProjection D m hm K s i =
      b ≫ L.quotientFieldFiniteFlagProjection D m hm K s i) : a = b := by
  apply (cancel_mono (L.quotientFieldFiniteFlagInclusion D m hm K s)).mp
  apply CategoryTheory.Limits.Pi.hom_ext
  intro i
  simpa only [Category.assoc,quotientFieldFiniteFlagProjection] using h i

/-- Both whole finite-flag transforms satisfy the unit law. -/
theorem quotientFieldFiniteFlagTransform_one (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    lift 1 z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d = z := by
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
  intro i
  simp only [Category.assoc,L.quotientFieldFiniteFlagTransform_component,
    L.quotientFieldGraphGlobalTransform_one_tests]

/-- Exact forward and reverse multiplication orders on every whole Scheme test. -/
theorem quotientFieldFiniteFlagTransform_ordered_mul (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g h : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    lift g (lift h z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s d =
      lift (if d then h*g else g*h) z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d := by
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
  intro i
  simp only [Category.assoc,L.quotientFieldFiniteFlagTransform_component]
  exact L.quotientFieldGraphGlobalTransform_ordered_mul D m hm K (s.get i) d X g h _

/-- Both old regular transforms are whole inverses for same group parameter. -/
theorem quotientFieldFiniteFlagTransform_inverse (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    lift g (lift g z ≫ L.quotientFieldFiniteFlagTransform D m hm K s d) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s (!d) = z := by
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
  intro i
  simp only [Category.assoc,L.quotientFieldFiniteFlagTransform_component]
  simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests
    D m hm K (s.get i) d X (lift g (z ≫ L.quotientFieldFiniteFlagProjection D m hm K s i))

theorem quotientFieldFiniteFlagTransform_mul
    (X : Over (NaiveOrthogonal.Base (A := K))) (g h : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    lift (g*h) z ≫ L.quotientFieldFiniteFlagTransform D m hm K s false =
      lift g (lift h z ≫ L.quotientFieldFiniteFlagTransform D m hm K s false) ≫
        L.quotientFieldFiniteFlagTransform D m hm K s false :=
  (L.quotientFieldFiniteFlagTransform_ordered_mul D m hm K s false X g h z).symm

theorem quotientFieldFiniteFlagTransform_group_inverse
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    lift g z ≫ L.quotientFieldFiniteFlagTransform D m hm K s true =
      lift g⁻¹ z ≫ L.quotientFieldFiniteFlagTransform D m hm K s false := by
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
  intro i
  simp only [Category.assoc,L.quotientFieldFiniteFlagTransform_component]
  exact L.quotientFieldGraphGlobalTransform_group_inverse D m hm K (s.get i) X g _

/-- Unitor diagram of same whole regular flag action. -/
theorem quotientFieldFiniteFlagAction_unitor :
    (η[L.quotientFieldIncidenceGroup D m hm K] ▷ L.quotientFieldFiniteFlagSpace D m hm K s) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false = (λ_ _).hom :=
  RepresentationProjectiveCharts.cartesianAction_unit_diagram _ _ _
    (L.quotientFieldFiniteFlagTransform_one D m hm K s false _ (𝟙 _))

/-- Associator/multiplication diagram of same whole regular flag action. -/
theorem quotientFieldFiniteFlagAction_associator :
    (μ[L.quotientFieldIncidenceGroup D m hm K] ▷ L.quotientFieldFiniteFlagSpace D m hm K s) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false = (α_ _ _ _).hom ≫
      ((L.quotientFieldIncidenceGroup D m hm K) ◁ L.quotientFieldFiniteFlagTransform D m hm K s false) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false :=
  RepresentationProjectiveCharts.cartesianAction_associator_diagram _ _ _
    (L.quotientFieldFiniteFlagTransform_mul D m hm K s)

/-- Whole-product regular map fixes same group parameter. -/
def quotientFieldFiniteFlagPairTransform (d : Bool) : L.quotientFieldFiniteFlagParameter D m hm K s ⟶
    L.quotientFieldFiniteFlagParameter D m hm K s :=
  lift (fst _ _) (L.quotientFieldFiniteFlagTransform D m hm K s d)

theorem quotientFieldFiniteFlagPairTransform_inverse (d : Bool) :
    L.quotientFieldFiniteFlagPairTransform D m hm K s d ≫
      L.quotientFieldFiniteFlagPairTransform D m hm K s (!d) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [quotientFieldFiniteFlagPairTransform,Category.assoc,lift_fst,Category.id_comp]
  · have h := L.quotientFieldFiniteFlagTransform_inverse D m hm K s d
      (L.quotientFieldFiniteFlagParameter D m hm K s) (fst _ _) (snd _ _)
    simpa only [quotientFieldFiniteFlagPairTransform,Category.assoc,lift_snd,lift_fst_snd,
      Category.id_comp] using h

def quotientFieldFiniteFlagPairIso : L.quotientFieldFiniteFlagParameter D m hm K s ≅
    L.quotientFieldFiniteFlagParameter D m hm K s where
  hom := L.quotientFieldFiniteFlagPairTransform D m hm K s false
  inv := L.quotientFieldFiniteFlagPairTransform D m hm K s true
  hom_inv_id := L.quotientFieldFiniteFlagPairTransform_inverse D m hm K s false
  inv_hom_id := L.quotientFieldFiniteFlagPairTransform_inverse D m hm K s true

/-- Closed finite-flag inclusion is equivariant under both regular operators. -/
theorem quotientFieldFiniteFlagTransform_equivariant (d : Bool) :
    L.quotientFieldFiniteFlagTransform D m hm K s d ≫
      L.quotientFieldFiniteFlagInclusion D m hm K s =
    (𝟙 (L.quotientFieldIncidenceGroup D m hm K) ⊗ₘ
      L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
      L.quotientFieldFiniteFlagAmbientTransform D m hm K s d := by
  have hp : lift (fst (L.quotientFieldIncidenceGroup D m hm K)
        (L.quotientFieldFiniteFlagSpace D m hm K s))
      (snd _ _ ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) =
      (𝟙 (L.quotientFieldIncidenceGroup D m hm K) ⊗ₘ
        L.quotientFieldFiniteFlagInclusion D m hm K s) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst,lift_snd,tensorHom_fst,tensorHom_snd,Category.comp_id]
  rw [L.quotientFieldFiniteFlagTransform_triangle,hp]

theorem quotientFieldFiniteFlagAmbientTransform_inverse (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s) :
    lift g (lift g v ≫ L.quotientFieldFiniteFlagAmbientTransform D m hm K s d) ≫
      L.quotientFieldFiniteFlagAmbientTransform D m hm K s (!d) = v := by
  apply CategoryTheory.Limits.Pi.hom_ext
  intro i
  simp only [Category.assoc,L.quotientFieldFiniteFlagAmbientTransform_component]
  simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests
    D m hm K (s.get i) d X (lift g (v ≫ CategoryTheory.Limits.Pi.π _ i))

/-- Every Scheme has a UNIQUE whole finite-flag lift before iff after EITHER old operator. -/
theorem quotientFieldFiniteFlagAmbientTransform_lift_iff (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s) :
    (∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
        lift g v ≫ L.quotientFieldFiniteFlagAmbientTransform D m hm K s d) ↔
    (∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s = v) := by
  have he : ∀ (b : Bool) (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s),
      (lift g z ≫ L.quotientFieldFiniteFlagTransform D m hm K s b) ≫
        L.quotientFieldFiniteFlagInclusion D m hm K s =
      lift g (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫
        L.quotientFieldFiniteFlagAmbientTransform D m hm K s b := by
    intro b z
    rw [Category.assoc,L.quotientFieldFiniteFlagTransform_triangle,← Category.assoc]
    congr 1
    simp only [comp_lift,← Category.assoc,lift_fst,lift_snd]
  constructor
  · rintro ⟨z,hz,_⟩
    have ht := he (!d) z
    rw [hz,L.quotientFieldFiniteFlagAmbientTransform_inverse] at ht
    exact ⟨_,ht,fun t ht' => (cancel_mono
      (L.quotientFieldFiniteFlagInclusion D m hm K s)).mp (ht'.trans ht.symm)⟩
  · rintro ⟨z,hz,_⟩
    have ht := he d z
    rw [hz] at ht
    exact ⟨_,ht,fun t ht' => (cancel_mono
      (L.quotientFieldFiniteFlagInclusion D m hm K s)).mp (ht'.trans ht.symm)⟩

/-- Both whole-product inverse arrows fix same group parameter exactly. -/
theorem quotientFieldFiniteFlagPairIso_fst :
    (L.quotientFieldFiniteFlagPairIso D m hm K s).hom ≫ fst _ _ = fst _ _ ∧
      (L.quotientFieldFiniteFlagPairIso D m hm K s).inv ≫ fst _ _ = fst _ _ :=
  ⟨lift_fst _ _,lift_fst _ _⟩

end LocalDensityMass.BasedLattice
