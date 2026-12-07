import LocalDensityMass.Foundations.FlagVarieties.Families.FlagFamilyAction
import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagGeometry
import LocalDensityMass.Foundations.FlagVarieties.Families.AmbientConnected
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.NoetherianClosedOrbit

/-! Correct rational point space of the same finite flag scheme.
The operators below act on CLOSED points. Local closedness of their orbits is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
universe u
namespace LocalDensityMass.ClosedPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Over-terminal rational maps correspond to CLOSED points, not all scheme points. -/
def overEquiv (Y : Over (NaiveOrthogonal.Base (A := K))) [LocallyOfFiniteType Y.hom] :
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ Y) ≃ closedPoints Y.left where
  toFun p := pointEquivClosedPoint Y.hom ⟨p.left,p.w⟩
  invFun x := Over.homMk (pointOfClosedPoint Y.hom x.1 x.2) (pointOfClosedPoint_comp _ _ _)
  left_inv p := by
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val ((pointEquivClosedPoint Y.hom).left_inv ⟨p.left,p.w⟩)
  right_inv x := (pointEquivClosedPoint Y.hom).right_inv x

/-- The point is evaluation of the whole map at the unique base point. -/
theorem overEquiv_value (Y : Over (NaiveOrthogonal.Base (A := K))) [LocallyOfFiniteType Y.hom]
    (p : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ Y) :
    (overEquiv Y p).val = p.left (IsLocalRing.closedPoint K) := rfl
end LocalDensityMass.ClosedPoints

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


local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- The family classes at Spec K classify precisely the old flag CLOSED points. -/
def quotientFieldFlagClosedPointEquiv :
    L.quotientFieldFlagClass D m hm K s (X := P) ≃
      closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  exact (L.quotientFieldFlagClassEquiv D m hm K s bs).trans
    (ClosedPoints.overEquiv (L.quotientFieldFiniteFlagSpace D m hm K s))

/-- The derived classifier is retained literally by evaluation. -/
theorem quotientFieldFlagClosedPointEquiv_value
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q).val =
      (L.quotientFieldFlagClassEquiv D m hm K s bs q).left
        (IsLocalRing.closedPoint K) := rfl

/-- Closed-point equality detects both whole source-and-quotient stage comparisons. -/
theorem quotientFieldFlag_same_iff_closedPoint
    (F0 G0 : L.quotientFieldFlagFamily D m hm K s (X := P)) :
    L.quotientFieldFlagSame D m hm K s F0 G0 ↔
      L.quotientFieldFlagClosedPointEquiv D m hm K s bs
        (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0) =
      L.quotientFieldFlagClosedPointEquiv D m hm K s bs
        (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) G0) := by
  constructor
  · intro h
    exact congrArg (L.quotientFieldFlagClosedPointEquiv D m hm K s bs) (Quotient.sound h)
  · intro h
    exact Quotient.exact ((L.quotientFieldFlagClosedPointEquiv D m hm K s bs).injective h)

attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- Same connected smooth H, through its exact old inclusion, acts on CLOSED points. -/
def quotientFieldFlagClosedTransform (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left :=
  let e := L.quotientFieldFlagClosedPointEquiv D m hm K s bs
  e (L.quotientFieldFlagClassTransform D m hm K s bs d
    (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) (e.symm x))

/-- The existing represented class operator and this closed-point operator agree. -/
theorem quotientFieldFlagClosedTransform_class (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    L.quotientFieldFlagClosedTransform D m hm K s bs d g
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
    L.quotientFieldFlagClosedPointEquiv D m hm K s bs
      (L.quotientFieldFlagClassTransform D m hm K s bs d
        (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q) := by
  simp only [quotientFieldFlagClosedTransform,Equiv.symm_apply_apply]

/-- Both old operators retain the unit after restriction to same H. -/
theorem quotientFieldFlagClosedTransform_one (d : Bool)
    (x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    L.quotientFieldFlagClosedTransform D m hm K s bs d 1 x = x := by
  simp only [quotientFieldFlagClosedTransform,MonObj.one_comp,
    L.quotientFieldFlagClassTransform_one,Equiv.apply_symm_apply]

/-- Exact forward g*h and reverse h*g remain unchanged in same H. -/
theorem quotientFieldFlagClosedTransform_mul (d : Bool)
    (g h : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    L.quotientFieldFlagClosedTransform D m hm K s bs d g
      (L.quotientFieldFlagClosedTransform D m hm K s bs d h x) =
    L.quotientFieldFlagClosedTransform D m hm K s bs d (if d then h*g else g*h) x := by
  simp only [quotientFieldFlagClosedTransform,Equiv.symm_apply_apply,
    L.quotientFieldFlagClassTransform_ordered_mul]
  cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,MonObj.mul_comp]

/-- Both whole inverse operators are inverse bijections of CLOSED points. -/
theorem quotientFieldFlagClosedTransform_inverse (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    L.quotientFieldFlagClosedTransform D m hm K s bs (!d) g
      (L.quotientFieldFlagClosedTransform D m hm K s bs d g x) = x := by
  simp only [quotientFieldFlagClosedTransform,Equiv.symm_apply_apply,
    L.quotientFieldFlagClassTransform_inverse,Equiv.apply_symm_apply]

/-- Explicit ordinary point-action DATA; not a new Scheme Action/Mod instance. -/
def quotientFieldFlagClosedMulAction :
    MulAction (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) where
  smul := L.quotientFieldFlagClosedTransform D m hm K s bs false
  one_smul := L.quotientFieldFlagClosedTransform_one D m hm K s bs false
  mul_smul g h x := (L.quotientFieldFlagClosedTransform_mul D m hm K s bs false g h x).symm

/-- The correct CLOSED-point subspace is Noetherian, without asserting all points closed. -/
theorem quotientFieldFlagClosedPoints_noetherian :
    TopologicalSpace.NoetherianSpace
      (closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) := by
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  infer_instance

/-- Whole locally closed sets have the same closure as their CLOSED points.
This does not assert local closedness of arbitrary H-orbits. -/
theorem quotientFieldFlag_closedPoints_closure
    (S : Set (L.quotientFieldFiniteFlagSpace D m hm K s).left)
    (hS : IsLocallyClosed S) :
    closure (S ∩ closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) =
      closure S := by
  letI := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  exact JacobsonSpace.closure_inter_closedPoints_eq_closure hS


/-- The old regular Scheme map for a fixed rational point of same H. -/
def quotientFieldFlagClosedRegularMap (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    L.quotientFieldFiniteFlagSpace D m hm K s ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  lift (toUnit _ ≫ g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) (𝟙 _) ≫
    L.quotientFieldFiniteFlagTransform D m hm K s d

/-- The transported operator is EXACTLY the old regular map on the closed-point subspace. -/
theorem quotientFieldFlagClosedTransform_value (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :
    (L.quotientFieldFlagClosedTransform D m hm K s bs d g x).val =
      (L.quotientFieldFlagClosedRegularMap D m hm K s d g).left x.val := by
  obtain ⟨q,rfl⟩ := (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).surjective x
  rw [L.quotientFieldFlagClosedTransform_class D m hm K s bs,
    L.quotientFieldFlagClosedPointEquiv_value D m hm K s bs,
    L.quotientFieldFlagClassTransform_classifier D m hm K s bs,
    L.quotientFieldFlagClosedPointEquiv_value D m hm K s bs]
  have he : lift (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)
      (L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫
        L.quotientFieldFiniteFlagTransform D m hm K s d =
      L.quotientFieldFlagClassEquiv D m hm K s bs q ≫
        L.quotientFieldFlagClosedRegularMap D m hm K s d g := by
    simp only [quotientFieldFlagClosedRegularMap,← Category.assoc,
      comp_lift,comp_toUnit,toUnit_unit,Category.id_comp,Category.comp_id]
  exact congrArg (fun z => z.left (IsLocalRing.closedPoint K)) he

/-- Both rational operators are continuous for the induced closed-point topology. -/
theorem quotientFieldFlagClosedTransform_continuous (d : Bool)
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    Continuous (L.quotientFieldFlagClosedTransform D m hm K s bs d g) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (L.quotientFieldFlagClosedTransform D m hm K s bs d g x).val)
  simp only [L.quotientFieldFlagClosedTransform_value D m hm K s bs]
  exact (L.quotientFieldFlagClosedRegularMap D m hm K s d g).left.continuous.comp continuous_subtype_val

/-- Explicit continuity DATA for the ordinary H(K) point action, with no global instance. -/
theorem quotientFieldFlagClosedContinuous :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    ContinuousConstSMul (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  exact ⟨L.quotientFieldFlagClosedTransform_continuous D m hm K s bs false⟩

/-- H(K) closed-point orbit membership is exactly the represented class orbit. -/
theorem quotientFieldFlagClosedOrbit_iff_class
    (q r : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    L.quotientFieldFlagClosedPointEquiv D m hm K s bs r ∈
      MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) ↔
      ∃ g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
        L.quotientFieldFlagClassTransform D m hm K s bs false
          (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q = r := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  change (∃ g, L.quotientFieldFlagClosedTransform D m hm K s bs false g
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
      L.quotientFieldFlagClosedPointEquiv D m hm K s bs r) ↔ _
  simp only [L.quotientFieldFlagClosedTransform_class D m hm K s bs,
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).injective.eq_iff]

/-- Conditional extraction on the CORRECT closed-point space. The local-orbit
closedness premise is explicit and remains an independent geometric obligation. -/
theorem quotientFieldFlag_exists_closedOrbit
    (hs : s.Pairwise (· ≤ ·)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    (∀ x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left,
      IsLocallyClosed (MulAction.orbit
        (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) x)) →
    ∃ x : closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left,
      IsClosed (MulAction.orbit
        (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) x) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  letI := L.quotientFieldFlagClosedContinuous D m hm K s bs
  letI := L.quotientFieldFlagClosedPoints_noetherian D m hm K s
  letI : Nonempty (closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left) :=
    ⟨L.quotientFieldFlagClosedPointEquiv D m hm K s bs
      (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s)
        (L.quotientFieldFlagBaseFamily D m hm K s bs hs P))⟩
  exact NoetherianClosedOrbit.exists_closed_orbit


/-- Both operators give a homeomorphism of the CLOSED-point space. -/
def quotientFieldFlagClosedHomeomorph
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left ≃ₜ
      closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left where
  toFun := L.quotientFieldFlagClosedTransform D m hm K s bs false g
  invFun := L.quotientFieldFlagClosedTransform D m hm K s bs true g
  left_inv := L.quotientFieldFlagClosedTransform_inverse D m hm K s bs false g
  right_inv := L.quotientFieldFlagClosedTransform_inverse D m hm K s bs true g
  continuous_toFun := L.quotientFieldFlagClosedTransform_continuous D m hm K s bs false g
  continuous_invFun := L.quotientFieldFlagClosedTransform_continuous D m hm K s bs true g

/-- Rational H-orbit equivalence of raw families retains both whole stage Isos.
The transformed representative is the explicitly normalized universal one, not a raw twist. -/
theorem quotientFieldFlagClosedOrbit_iff_whole
    (F0 G0 : L.quotientFieldFlagFamily D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    L.quotientFieldFlagClosedPointEquiv D m hm K s bs
      (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) G0) ∈
      MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs
          (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0)) ↔
    ∃ g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      L.quotientFieldFlagSame D m hm K s
        (L.quotientFieldFlagTransformedUniversal D m hm K s bs false
          (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) F0) G0 := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  refine (L.quotientFieldFlagClosedOrbit_iff_class D m hm K s bs
    (show L.quotientFieldFlagClass D m hm K s (X := P) from
      Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0)
    (show L.quotientFieldFlagClass D m hm K s (X := P) from
      Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) G0)).trans ?_
  constructor
  · rintro ⟨g,hg⟩
    have hq := (L.quotientFieldFlagTransformedUniversal_class D m hm K s bs false
      (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) F0).trans hg
    exact ⟨g,Quotient.exact hq⟩
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    exact (L.quotientFieldFlagTransformedUniversal_class D m hm K s bs false
      (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) F0).symm.trans (Quotient.sound hg)

end LocalDensityMass.BasedLattice
