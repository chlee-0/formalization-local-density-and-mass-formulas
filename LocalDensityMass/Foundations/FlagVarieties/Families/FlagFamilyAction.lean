import LocalDensityMass.Foundations.FlagVarieties.Families.FlagFamily
import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagStabilizer

/-! Represented class actions of the regular maps and whole orbit-family stabilizers. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.SubspaceGraphChart
/-- A whole target Iso transports UNIQUE factor maps in both directions with its entire triangle. -/
theorem wholeIso_unique_factor_iff {C : Type*} [Category C] {X Y Z E : C}
    (e : Y ≅ Z) (i : Y ⟶ E) (j : Z ⟶ E) (he : e.hom ≫ j = i) (p : X ⟶ E) :
    (∃! f : X ⟶ Y, f ≫ i = p) ↔ ∃! g : X ⟶ Z, g ≫ j = p := by
  have hi : e.inv ≫ i = j := wholeIso_inverse_inclusion e j i he
  constructor
  · rintro ⟨f,hf,hu⟩
    refine ⟨f ≫ e.hom,?_,?_⟩
    · change (f ≫ e.hom) ≫ j = p
      rw [Category.assoc,he,hf]
    · intro g hg
      have h : g ≫ e.inv = f := hu _ (by change (g ≫ e.inv) ≫ i = p; rw [Category.assoc,hi,hg])
      have hh := congrArg (fun z => z ≫ e.hom) h
      simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using hh
  · rintro ⟨g,hg,hu⟩
    refine ⟨g ≫ e.inv,?_,?_⟩
    · change (g ≫ e.inv) ≫ i = p
      rw [Category.assoc,hi,hg]
    · intro f hf
      have h : f ≫ e.hom = g := hu _ (by change (f ≫ e.hom) ≫ j = p; rw [Category.assoc,he,hf])
      have hh := congrArg (fun z => z ≫ e.inv) h
      simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh
end LocalDensityMass.SubspaceGraphChart

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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

/-- Canonical action on represented CLASSES through the same old regular Scheme map.
This does not define an ambient twist action on arbitrary raw family data. -/
def quotientFieldFlagClassTransform (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := X)) : L.quotientFieldFlagClass D m hm K s (X := X) :=
  (L.quotientFieldFlagClassEquiv D m hm K s bs).symm (lift g (L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d)

/-- The classifying equivalence intertwines both exact old regular transforms. -/
theorem quotientFieldFlagClassTransform_classifier (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := X)) : L.quotientFieldFlagClassEquiv D m hm K s bs (L.quotientFieldFlagClassTransform D m hm K s bs d g q) = lift g (L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d :=
  (L.quotientFieldFlagClassEquiv D m hm K s bs).apply_symm_apply _

/-- Both class transforms have the old unit, on every scheme test. -/
theorem quotientFieldFlagClassTransform_one (d : Bool) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassTransform D m hm K s bs d 1 q = q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs]
  exact L.quotientFieldFiniteFlagTransform_one D m hm K s d X _

/-- The two represented class operators retain the exact FORWARD and REVERSE multiplication orders. -/
theorem quotientFieldFlagClassTransform_ordered_mul (d : Bool)
    (g h : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassTransform D m hm K s bs d g (L.quotientFieldFlagClassTransform D m hm K s bs d h q) = L.quotientFieldFlagClassTransform D m hm K s bs d (if d then h*g else g*h) q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs]
  exact L.quotientFieldFiniteFlagTransform_ordered_mul D m hm K s d X g h _

/-- Both old regular operators are inverse bijections on the family classes. -/
theorem quotientFieldFlagClassTransform_inverse (d : Bool)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) : L.quotientFieldFlagClassTransform D m hm K s bs (!d) g (L.quotientFieldFlagClassTransform D m hm K s bs d g q) = q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs]
  exact L.quotientFieldFiniteFlagTransform_inverse D m hm K s d X g _

/-- The inverse old operator is the forward class operator at the inverse group point. -/
theorem quotientFieldFlagClassTransform_group_inverse
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) : L.quotientFieldFlagClassTransform D m hm K s bs true g q = L.quotientFieldFlagClassTransform D m hm K s bs false g⁻¹ q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs]
  exact L.quotientFieldFiniteFlagTransform_group_inverse D m hm K s X g _

/-- Every Scheme test intertwines the represented action with family class pullback. -/
theorem quotientFieldFlagClassTransform_natural (d : Bool) (f : Y ⟶ X)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassPullback D m hm K s bs f (L.quotientFieldFlagClassTransform D m hm K s bs d g q) = L.quotientFieldFlagClassTransform D m hm K s bs d (f ≫ g) (L.quotientFieldFlagClassPullback D m hm K s bs f q) := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassEquiv_pullback D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClassEquiv_pullback D m hm K s bs]
  rw [← Category.assoc,comp_lift]

/-- Equivariance is an equation of the representing NatIso component. -/
theorem quotientFieldFlagRepresentingIso_transform (d : Bool)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    ((L.quotientFieldFlagRepresentingIso D m hm K s bs).hom.app (Opposite.op X)) (L.quotientFieldFlagClassTransform D m hm K s bs d g q) =
      ULift.up (lift g (L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d) := by
  change ULift.up (L.quotientFieldFlagClassEquiv D m hm K s bs (L.quotientFieldFlagClassTransform D m hm K s bs d g q)) = _
  exact congrArg ULift.up (L.quotientFieldFlagClassTransform_classifier D m hm K s bs d g q)

/-- A fixed family CLASS is exactly a fixed whole old flag Scheme map. -/
theorem quotientFieldFlagClassTransform_fixed_iff (d : Bool)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassTransform D m hm K s bs d g q = q ↔ lift g (L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d = L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  constructor
  · intro h
    exact (L.quotientFieldFlagClassTransform_classifier D m hm K s bs d g q).symm.trans
      (congrArg (L.quotientFieldFlagClassEquiv D m hm K s bs) h)
  · intro h
    apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
    exact (L.quotientFieldFlagClassTransform_classifier D m hm K s bs d g q).trans h

/-- The normalized orbit representative is universal data at the old transformed map.
It is deliberately distinct from an unproved raw ambient-automorphism action on F. -/
def quotientFieldFlagTransformedUniversal (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (F0 : L.quotientFieldFlagFamily D m hm K s (X := X)) : L.quotientFieldFlagFamily D m hm K s (X := X) :=
  L.quotientFieldUniversalFlag D m hm K s bs (lift g (L.quotientFieldFlagClassifier D m hm K s bs F0) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d)

/-- Both source+quotient stage comparisons express the normalized fixed-family condition. -/
theorem quotientFieldFlagTransformedUniversal_same_iff (d : Bool)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (F0 : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagTransformedUniversal D m hm K s bs d g F0) F0 ↔ lift g (L.quotientFieldFlagClassifier D m hm K s bs F0) ≫ L.quotientFieldFiniteFlagTransform D m hm K s d = L.quotientFieldFlagClassifier D m hm K s bs F0 := by
  rw [L.quotientFieldFlagSame_iff_classifier D m hm K s bs,
    quotientFieldFlagTransformedUniversal,
    L.quotientFieldFlagClassifier_universal D m hm K s bs]

/-- The normalized representative has exactly the represented action class. -/
theorem quotientFieldFlagTransformedUniversal_class (d : Bool)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (F0 : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) (L.quotientFieldFlagTransformedUniversal D m hm K s bs d g F0) =
      L.quotientFieldFlagClassTransform D m hm K s bs d g (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0) := rfl

/-- The forward and inverse represented class operators have exactly the same fixed classes. -/
theorem quotientFieldFlagClassTransform_fixed_inverse_iff
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassTransform D m hm K s bs true g q = q ↔ L.quotientFieldFlagClassTransform D m hm K s bs false g q = q := by
  constructor
  · intro h
    have hi := L.quotientFieldFlagClassTransform_inverse D m hm K s bs true g q
    rw [h] at hi
    exact hi
  · intro h
    have hi := L.quotientFieldFlagClassTransform_inverse D m hm K s bs false g q
    rw [h] at hi
    exact hi

variable (hs : s.Pairwise (· ≤ ·))

/-- Universal stage data at the same zero flag. -/
def quotientFieldFlagBaseFamily (X : Over (NaiveOrthogonal.Base (A := K))) : L.quotientFieldFlagFamily D m hm K s (X := X) :=
  L.quotientFieldUniversalFlag D m hm K s bs (L.quotientFieldFiniteFlagBasepoint D m hm K s hs X)

/-- Universal stage data at the same regular orbit map. -/
def quotientFieldFlagOrbitFamily (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) : L.quotientFieldFlagFamily D m hm K s (X := X) :=
  L.quotientFieldUniversalFlag D m hm K s bs (g ≫ L.quotientFieldFiniteFlagOrbitMap D m hm K s hs d)

/-- The base family's derived classifier is exactly the same old zero flag. -/
theorem quotientFieldFlagBaseFamily_classifier (X : Over (NaiveOrthogonal.Base (A := K))) :
    L.quotientFieldFlagClassifier D m hm K s bs (L.quotientFieldFlagBaseFamily D m hm K s bs hs X) = L.quotientFieldFiniteFlagBasepoint D m hm K s hs X :=
  L.quotientFieldFlagClassifier_universal D m hm K s bs _

/-- The orbit family's derived classifier is exactly the old whole regular orbit map test. -/
theorem quotientFieldFlagOrbitFamily_classifier (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    L.quotientFieldFlagClassifier D m hm K s bs (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g) = g ≫ L.quotientFieldFiniteFlagOrbitMap D m hm K s hs d :=
  L.quotientFieldFlagClassifier_universal D m hm K s bs _

/-- The base families have whole source+quotient comparisons under every test. -/
theorem quotientFieldFlagBaseFamily_natural (f : Y ⟶ X) :
    L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagPullback D m hm K s bs f (L.quotientFieldFlagBaseFamily D m hm K s bs hs X)) (L.quotientFieldFlagBaseFamily D m hm K s bs hs Y) := by
  apply (L.quotientFieldFlagSame_iff_classifier D m hm K s bs _ _).mpr
  rw [L.quotientFieldFlagClassifier_pullback D m hm K s bs,
    L.quotientFieldFlagBaseFamily_classifier D m hm K s bs hs,
    L.quotientFieldFlagBaseFamily_classifier D m hm K s bs hs,
    L.quotientFieldFiniteFlagBasepoint_natural D m hm K s hs]

/-- Tests preserve the orbit-family diagrams, with both whole stage Isos. -/
theorem quotientFieldFlagOrbitFamily_natural (d : Bool) (f : Y ⟶ X)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) : L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagPullback D m hm K s bs f (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g)) (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d (f ≫ g)) := by
  apply (L.quotientFieldFlagSame_iff_classifier D m hm K s bs _ _).mpr
  rw [L.quotientFieldFlagClassifier_pullback D m hm K s bs,
    L.quotientFieldFlagOrbitFamily_classifier D m hm K s bs hs,
    L.quotientFieldFlagOrbitFamily_classifier D m hm K s bs hs,Category.assoc]

/-- Acting on the base class gives exactly the orbit-family class. -/
theorem quotientFieldFlagClassTransform_base (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    L.quotientFieldFlagClassTransform D m hm K s bs d g (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X)) =
      Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g) := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  change (L.quotientFieldFlagClassEquiv D m hm K s bs)
      ((L.quotientFieldFlagClassEquiv D m hm K s bs).symm
        (lift g (L.quotientFieldFlagClassifier D m hm K s bs
          (L.quotientFieldFlagBaseFamily D m hm K s bs hs X)) ≫
          L.quotientFieldFiniteFlagTransform D m hm K s d)) =
    L.quotientFieldFlagClassifier D m hm K s bs
      (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g)
  rw [(L.quotientFieldFlagClassEquiv D m hm K s bs).apply_symm_apply]
  rw [L.quotientFieldFlagBaseFamily_classifier D m hm K s bs hs,
    L.quotientFieldFlagOrbitFamily_classifier D m hm K s bs hs,
    L.quotientFieldFiniteFlagOrbitMap_tests D m hm K s hs]

/-- Both whole stage Isos/triangles characterize the same orbit-map fibre, on every Scheme. -/
theorem quotientFieldFlagOrbitFamily_same_iff (d : Bool) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X) ↔ g ≫ L.quotientFieldFiniteFlagOrbitMap D m hm K s hs d = L.quotientFieldFiniteFlagBasepoint D m hm K s hs X := by
  rw [L.quotientFieldFlagSame_iff_classifier D m hm K s bs,
    L.quotientFieldFlagOrbitFamily_classifier D m hm K s bs hs,
    L.quotientFieldFlagBaseFamily_classifier D m hm K s bs hs]

/-- UNIQUE whole old coefficient-group lifts are exactly the whole orbit-family comparisons. -/
theorem quotientFieldFlagFamily_closed_lift_iff (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! h : X ⟶ L.quotientFieldFlagClosedObject D m hm K s, h ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
      L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagOrbitFamily D m hm K s bs hs false g) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X) :=
  (L.quotientFieldFiniteFlagOrbitMap_lift_iff D m hm K s hs X g).trans
    (L.quotientFieldFlagOrbitFamily_same_iff D m hm K s bs hs false g).symm

/-- The precise represented-class stabilizer is the same whole coefficient subgroup. -/
theorem quotientFieldFlagClass_base_fixed_iff (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! h : X ⟶ L.quotientFieldFlagClosedObject D m hm K s, h ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
      L.quotientFieldFlagClassTransform D m hm K s bs false g (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X)) =
        Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X) := by
  rw [L.quotientFieldFlagClassTransform_base D m hm K s bs hs]
  refine (L.quotientFieldFlagFamily_closed_lift_iff D m hm K s bs hs g).trans ?_
  constructor
  · intro h; exact Quotient.sound h
  · intro h; exact Quotient.exact h

/-- UNIQUE tests into the orbit pullback fibre classify both whole stage comparisons. -/
theorem quotientFieldFlagFamily_fibre_lift_iff (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! h : X ⟶ L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs,
      h ≫ pullback.fst _ _ = g) ↔ L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagOrbitFamily D m hm K s bs hs false g) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X) :=
  (wholeIso_unique_factor_iff (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs)
    (L.quotientFieldFlagClosedInclusion D m hm K s) (pullback.fst _ _)
    (L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K s hs).1 g).symm.trans
      (L.quotientFieldFlagFamily_closed_lift_iff D m hm K s bs hs g)

/-- Every test of a whole family-stabilizer condition pulls back with data. -/
theorem quotientFieldFlagFamily_fixed_precompose (d : Bool) (f : Y ⟶ X)
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) (h : L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d g) (L.quotientFieldFlagBaseFamily D m hm K s bs hs X)) :
    L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagOrbitFamily D m hm K s bs hs d (f ≫ g)) (L.quotientFieldFlagBaseFamily D m hm K s bs hs Y) := by
  apply (L.quotientFieldFlagOrbitFamily_same_iff D m hm K s bs hs d (f ≫ g)).mpr
  have he := (L.quotientFieldFlagOrbitFamily_same_iff D m hm K s bs hs d g).mp h
  rw [Category.assoc,he,L.quotientFieldFiniteFlagBasepoint_natural D m hm K s hs]

omit s bs hs in
/-- Same chosen Borel on every Scheme, not a reduced/fibre-point substitute or new maximum. -/
theorem quotientFieldBorelFlagFamily_lift_iff
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = g) ↔
      L.quotientFieldFlagSame D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K)
        (L.quotientFieldFlagOrbitFamily D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) false g)
        (L.quotientFieldFlagBaseFamily D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) X) :=
  (wholeIso_unique_factor_iff (L.schemeQuotientFieldBorelFlagStabilizerIso D m hm K)
    (L.quotientFieldBorel D m hm K).inclusion (pullback.fst _ _)
    (L.quotientFieldBorelFlagStabilizer_triangle D m hm K) g).trans
      (L.quotientFieldFlagFamily_fibre_lift_iff D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) g)

omit s bs hs in
/-- The exact same chosen Borel stabilizes the base-FAMILY CLASS under its old regular action. -/
theorem quotientFieldBorelFlagClass_fixed_iff
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = g) ↔
    L.quotientFieldFlagClassTransform D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 false g
      (Quotient.mk (L.quotientFieldFlagSetoid D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K))
        (L.quotientFieldFlagBaseFamily D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) X)) =
      Quotient.mk (L.quotientFieldFlagSetoid D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K))
        (L.quotientFieldFlagBaseFamily D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) X) := by
  have hc := L.quotientFieldFlagClass_base_fixed_iff D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) g
  have hf := L.quotientFieldFlagFamily_closed_lift_iff D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 (L.quotientFieldBorelFlag_ordered D m hm K) g
  exact (L.quotientFieldBorelFlagFamily_lift_iff D m hm K bs0 g).trans (hf.symm.trans hc)

end LocalDensityMass.BasedLattice
