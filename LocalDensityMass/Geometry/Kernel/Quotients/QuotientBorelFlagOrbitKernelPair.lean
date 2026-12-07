import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitLocallyClosed
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Whole stabilizer fibres and kernel pairs of the connected-H flag orbit maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.WholeOrbitStabilizer
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {G Z : Over B} [GrpObj G]
  (f : G ⟶ Z) (p : 𝟙_ (Over B) ⟶ Z)
  (h1 : ∀ (X : Over B), (1 : X ⟶ G) ≫ f = toUnit X ≫ p)
  (hd : ∀ (X : Over B) (a b : X ⟶ G), a ≫ f = b ≫ f ↔
    (a⁻¹*b) ≫ f = toUnit X ≫ p)

/-- Exact stabilizer subgroup on ALL Scheme tests, retaining its entire fibre equation. -/
def subgroup (X : Over B) : Subgroup (X ⟶ G) where
  carrier := {a | a ≫ f = toUnit X ≫ p}
  one_mem' := h1 X
  inv_mem' {a} ha := by
    change a⁻¹ ≫ f = toUnit X ≫ p
    have h := (hd X a 1).mp (ha.trans (h1 X).symm)
    simpa only [mul_one] using h
  mul_mem' {a b} ha hb := by
    change (a*b) ≫ f = toUnit X ≫ p
    have h := (hd X a 1).mp (ha.trans (h1 X).symm)
    have hi : a⁻¹ ≫ f = toUnit X ≫ p := by simpa only [mul_one] using h
    have hh := (hd X a⁻¹ b).mp (hi.trans hb.symm)
    simpa only [inv_inv] using hh

/-- True group-valued stabilizer presheaf, with data precomposition. -/
def pointPresheaf : (Over B)ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (subgroup f p h1 hd X.unop)
  map a := GrpCat.ofHom {
    toFun g := ⟨a.unop ≫ g.val,by
      change (a.unop ≫ g.val) ≫ f = toUnit _ ≫ p
      rw [Category.assoc,show g.val ≫ f = toUnit _ ≫ p from g.property,
        ← Category.assoc,comp_toUnit]⟩
    map_one' := Subtype.ext (MonObj.comp_one _)
    map_mul' a b := Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact Subtype.ext (Category.id_comp _)
  map_comp a b := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact Subtype.ext (Category.assoc _ _ _)

/-- The pullback represents this subgroup, on arbitrary Scheme tests. -/
def pointsEquiv (X : Over B) : (X ⟶ pullback f p) ≃ subgroup f p h1 hd X where
  toFun a := ⟨a ≫ pullback.fst f p,by
    change (a ≫ pullback.fst f p) ≫ f = toUnit X ≫ p
    rw [Category.assoc,pullback.condition,← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _⟩
  invFun a := pullback.lift a.val (toUnit X) a.property
  left_inv a := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact Subsingleton.elim _ _
  right_inv a := Subtype.ext (pullback.lift_fst _ _ _)

def represented : (pointPresheaf f p h1 hd ⋙ forget GrpCat).RepresentableBy (pullback f p) where
  homEquiv {X} := pointsEquiv f p h1 hd X
  homEquiv_comp _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Group structure on the whole stabilizer fibre, without an Action/Mod instance. -/
def groupObject : GrpObj (pullback f p) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf f p h1 hd) (represented f p h1 hd)

def pointsMulEquiv (X : Over B) :
    letI := groupObject f p h1 hd
    (X ⟶ pullback f p) ≃* subgroup f p h1 hd X := by
  letI := groupObject f p h1 hd
  exact {toEquiv := pointsEquiv f p h1 hd X
         map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf f p h1 hd)
           (represented f p h1 hd)).hom.app (op X)).hom.map_mul}

/-- The first projection is a group map for both whole diagrams. -/
theorem inclusion_group :
    letI := groupObject f p h1 hd
    IsMonHom (pullback.fst f p) := by
  letI := groupObject f p h1 hd
  let v (X : Over B) : (X ⟶ pullback f p) →* (X ⟶ G) :=
    (subgroup f p h1 hd X).subtype.comp (pointsMulEquiv f p h1 hd X).toMonoidHom
  constructor
  · rw [MonObj.one_eq_one,MonObj.one_eq_one]
    exact (v _).map_one
  · rw [MonObj.mul_eq_mul]
    have h := (v (pullback f p ⊗ pullback f p)).map_mul (fst _ _) (snd _ _)
    change (fst _ _ * snd _ _) ≫ pullback.fst f p = _ at h
    change (fst _ _ * snd _ _) ≫ pullback.fst f p =
      (pullback.fst f p ⊗ₘ pullback.fst f p) ≫ μ[G]
    rw [h]
    rfl

end LocalDensityMass.WholeOrbitStabilizer

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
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


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- Values of the same orbit map on every Scheme test, including nonreduced tests. -/
theorem quotientFieldFlagOrbit_all_tests (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q =
      lift (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)
        (toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫
          L.quotientFieldFiniteFlagTransform D m hm K s d := by
  simp only [quotientFieldFlagClosedOrbitMap,← Category.assoc,comp_lift,
    comp_toUnit]

/-- The whole unit fibre is based at the classifier. -/
theorem quotientFieldFlagOrbit_one
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (1 : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  rw [L.quotientFieldFlagOrbit_all_tests D m hm K s bs]
  rw [MonObj.one_comp]
  exact L.quotientFieldFiniteFlagTransform_one D m hm K s false X _

/-- Exact forward multiplication on arbitrary Scheme tests, for the H inclusion. -/
theorem quotientFieldFlagOrbit_mul_tests
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a b : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    lift (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)
        (b ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false =
    (a*b) ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q := by
  rw [L.quotientFieldFlagOrbit_all_tests D m hm K s bs false q b,
    L.quotientFieldFiniteFlagTransform_ordered_mul,
    L.quotientFieldFlagOrbit_all_tests D m hm K s bs false q (a*b),MonObj.mul_comp]
  rfl

/-- Equality in the whole orbit kernel pair is exactly the old inverse-difference stabilizer test. -/
theorem quotientFieldFlagOrbit_difference_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a b : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      b ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q ↔
    (a⁻¹*b) ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  constructor
  · intro h
    rw [← L.quotientFieldFlagOrbit_mul_tests D m hm K s bs q a⁻¹ b,← h,
      L.quotientFieldFlagOrbit_mul_tests,inv_mul_cancel,
      L.quotientFieldFlagOrbit_one]
  · intro h
    have hc := congrArg (fun z => lift
      (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) z ≫
        L.quotientFieldFiniteFlagTransform D m hm K s false) h
    rw [L.quotientFieldFlagOrbit_mul_tests,mul_inv_cancel_left] at hc
    exact (L.quotientFieldFlagOrbit_all_tests D m hm K s bs false q a).trans hc.symm

/-- The whole stabilizer fibre at an arbitrary represented class. -/
abbrev quotientFieldFlagStabilizerFibre
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :=
  pullback (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
    (L.quotientFieldFlagClassEquiv D m hm K s bs q)

/-- The first projection into the same connected H. -/
abbrev quotientFieldFlagStabilizerInclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagStabilizerFibre D m hm K s bs q ⟶
      L.quotientFieldAmbientConnectedObject D m hm K := pullback.fst _ _

/-- Every Scheme has a UNIQUE whole stabilizer-fibre lift exactly when it fixes the classifier. -/
theorem quotientFieldFlagStabilizer_lift_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a) ↔
    a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  constructor
  · rintro ⟨c,hc,_⟩
    rw [← hc,Category.assoc]
    change c ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.condition,← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨pullback.lift a (toUnit X) h,pullback.lift_fst _ _ _,?_⟩
    intro c hc
    apply pullback.hom_ext
    · exact hc.trans (pullback.lift_fst _ _ _).symm
    · exact Subsingleton.elim _ _

/-- The whole fibre projection is monic, without reducing its scheme structure. -/
theorem quotientFieldFlagStabilizer_mono
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Mono (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) := by
  constructor
  intro T a b h
  apply pullback.hom_ext h
  exact Subsingleton.elim _ _

/-- The stabilizer retains the whole orbit/basepoint square. -/
theorem quotientFieldFlagStabilizer_square
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsPullback (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).left
      (pullback.snd (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
        (L.quotientFieldFlagClassEquiv D m hm K s bs q)).left
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
      (L.quotientFieldFlagClassEquiv D m hm K s bs q).left :=
  (IsPullback.of_hasPullback _ _).map (Over.forget _)

/-- Arbitrary entire equal-image pairs have a unique inverse-difference lift. -/
theorem quotientFieldFlagOrbit_unique_difference
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a b : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (h : a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      b ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) :
    ∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a⁻¹*b :=
  (L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q _).mpr
    ((L.quotientFieldFlagOrbit_difference_iff D m hm K s bs q a b).mp h)

/-- The old whole right multiplication by this stabilizer fibre coequalizes the orbit map. -/
theorem quotientFieldFlagOrbit_right_invariant
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) ≫
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
    fst _ _ ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q := by
  let H := L.quotientFieldAmbientConnectedObject D m hm K
  let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
  let i := L.quotientFieldFlagStabilizerInclusion D m hm K s bs q
  have hi : (snd H S ≫ i) ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      toUnit (H ⊗ S) ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
    apply (L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q _).mp
    refine ⟨snd H S,rfl,?_⟩
    intro a ha
    letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
    exact (cancel_mono i).mp ha
  change (fst H S * (snd H S ≫ i)) ≫ _ = _
  rw [← L.quotientFieldFlagOrbit_mul_tests D m hm K s bs q,hi,
    ← L.quotientFieldFlagOrbit_all_tests D m hm K s bs]

/-- Group data of the whole stabilizer of every represented class. -/
def quotientFieldFlagStabilizerGroup
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    GrpObj (L.quotientFieldFlagStabilizerFibre D m hm K s bs q) :=
  WholeOrbitStabilizer.groupObject
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
    (L.quotientFieldFlagClassEquiv D m hm K s bs q)
    (fun X => L.quotientFieldFlagOrbit_one D m hm K s bs q)
    (fun X a b => L.quotientFieldFlagOrbit_difference_iff D m hm K s bs q a b)

/-- Both whole group diagrams hold for the stabilizer inclusion into H. -/
theorem quotientFieldFlagStabilizer_group
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
    IsMonHom (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) :=
  WholeOrbitStabilizer.inclusion_group
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
    (L.quotientFieldFlagClassEquiv D m hm K s bs q)
    (fun X => L.quotientFieldFlagOrbit_one D m hm K s bs q)
    (fun X a b => L.quotientFieldFlagOrbit_difference_iff D m hm K s bs q a b)

/-- Entire kernel pair: H times the whole stabilizer fibre, with Scheme inverses. -/
def quotientFieldFlagOrbitKernelPairIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldAmbientConnectedObject D m hm K ⊗
        L.quotientFieldFlagStabilizerFibre D m hm K s bs q ≅
      pullback (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
        (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  letI := L.quotientFieldFlagStabilizerGroup D m hm K s bs q
  exact OrbitChartKernelPair.iso
    (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) (𝟙 _)
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
    (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q))
    (by simp only [Category.comp_id];rfl)
    (L.quotientFieldFlagOrbit_right_invariant D m hm K s bs q)
    (fun T a b h => by
      simpa only [Category.comp_id] using
        L.quotientFieldFlagOrbit_unique_difference D m hm K s bs q a b h)

/-- Whole stabilizer is closed in the same connected H. -/
theorem quotientFieldFlagStabilizer_closed
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsClosedImmersion (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).left := by
  letI : Subsingleton (NaiveOrthogonal.Base (A := K)) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  have hp : IsClosedImmersion (L.quotientFieldFlagClassEquiv D m hm K s bs q).left :=
    isClosedImmersion_of_comp_eq_id (Y := NaiveOrthogonal.Base (A := K))
      (L.quotientFieldFiniteFlagSpace D m hm K s).hom
      (L.quotientFieldFlagClassEquiv D m hm K s bs q).left
      (L.quotientFieldFlagClassEquiv D m hm K s bs q).w
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (L.quotientFieldFlagStabilizer_square D m hm K s bs q).flip hp

/-- Whole affine/finite type stabilizer geometry, with no smoothness/reducedness assertion. -/
theorem quotientFieldFlagStabilizer_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsAffine (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ∧
    LocallyOfFiniteType (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).hom := by
  letI := L.quotientFieldFlagStabilizer_closed D m hm K s bs q
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  constructor
  · exact isAffine_of_isAffineHom
      (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).left
  · rw [← (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q).w]
    infer_instance

/-- The forward whole kernel-pair Iso has its two projections. -/
theorem quotientFieldFlagOrbitKernelPairIso_hom_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).hom ≫ pullback.snd _ _ =
      RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

/-- Both inverse projection triangles, including the right multiplication. -/
theorem quotientFieldFlagOrbitKernelPairIso_inv_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).inv ≫ fst _ _ = pullback.fst _ _ ∧
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).inv ≫
      RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) = pullback.snd _ _ := by
  have h := L.quotientFieldFlagOrbitKernelPairIso_hom_projections D m hm K s bs q
  exact ⟨SubspaceGraphChart.wholeIso_inverse_inclusion _ _ _ h.1,
    SubspaceGraphChart.wholeIso_inverse_inclusion _ _ _ h.2⟩

/-- Both whole inverse equations, not only test-point bijectivity. -/
theorem quotientFieldFlagOrbitKernelPairIso_inverses
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).hom ≫
      (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).inv = 𝟙 _ ∧
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).inv ≫
      (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- The whole orbit is a kernel-pair square in Schemes. -/
theorem quotientFieldFlagOrbitKernelPair_scheme_square
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsPullback (fst (L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).left
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
  have h := L.quotientFieldFlagOrbitKernelPairIso_hom_projections D m hm K s bs q
  exact (IsPullback.of_iso_pullback
    ⟨(L.quotientFieldFlagOrbit_right_invariant D m hm K s bs q).symm⟩
    (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q) h.1 h.2).map (Over.forget _)

/-- Unique whole stabilizer lifts are exactly fixed pulled-back family classes, on every Scheme. -/
theorem quotientFieldFlagStabilizer_fixed_class_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a) ↔
    L.quotientFieldFlagClassTransform D m hm K s bs false
      (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)
      (L.quotientFieldFlagClassPullback D m hm K s bs (toUnit X) q) =
    L.quotientFieldFlagClassPullback D m hm K s bs (toUnit X) q := by
  rw [L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q,
    L.quotientFieldFlagClassTransform_fixed_iff,
    L.quotientFieldFlagClassEquiv_pullback,
    L.quotientFieldFlagOrbit_all_tests D m hm K s bs]

/-- Universal raw data at q, pulled back natively, retain both whole stage Isos/triangles. -/
theorem quotientFieldFlagStabilizer_whole_family_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a) ↔
    L.quotientFieldFlagSame D m hm K s
      (L.quotientFieldFlagTransformedUniversal D m hm K s bs false
        (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)
        (L.quotientFieldFlagPullback D m hm K s bs (toUnit X)
          (L.quotientFieldUniversalFlag D m hm K s bs
            (L.quotientFieldFlagClassEquiv D m hm K s bs q))))
      (L.quotientFieldFlagPullback D m hm K s bs (toUnit X)
        (L.quotientFieldUniversalFlag D m hm K s bs
          (L.quotientFieldFlagClassEquiv D m hm K s bs q))) := by
  rw [L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q,
    L.quotientFieldFlagTransformedUniversal_same_iff,
    L.quotientFieldFlagClassifier_pullback,
    L.quotientFieldFlagClassifier_universal,
    L.quotientFieldFlagOrbit_all_tests D m hm K s bs]

variable (hs : s.Pairwise (· ≤ ·))

/-- The same ordered zero-flag family class. -/
def quotientFieldFlagBaseClass :
    L.quotientFieldFlagClass D m hm K s (X := SpecPoint) :=
  Quotient.mk _ (L.quotientFieldFlagBaseFamily D m hm K s bs hs SpecPoint)

theorem quotientFieldFlagBaseClass_classifier :
    L.quotientFieldFlagClassEquiv D m hm K s bs
      (L.quotientFieldFlagBaseClass D m hm K s bs hs) =
    L.quotientFieldFiniteFlagBasepoint D m hm K s hs SpecPoint :=
  L.quotientFieldFlagBaseFamily_classifier D m hm K s bs hs SpecPoint

/-- The same base-class H orbit map is exact restriction of the old coefficient-group orbit map. -/
theorem quotientFieldFlagBaseClass_orbit :
    L.quotientFieldFlagClosedOrbitMap D m hm K s bs false
      (L.quotientFieldFlagBaseClass D m hm K s bs hs) =
    L.quotientFieldAmbientConnectedInclusion D m hm K ≫
      L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false := by
  rw [quotientFieldFlagClosedOrbitMap,
    L.quotientFieldFlagBaseClass_classifier]
  rw [L.quotientFieldFiniteFlagOrbitMap_tests]
  rw [L.quotientFieldFiniteFlagBasepoint_natural D m hm K s hs (toUnit _)]

omit s bs hs in
/-- The exact old chosen Borel inclusion in H has the same entire base-class stabilizer criterion. -/
theorem quotientFieldBorelFlagH_lift_iff
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (∃! b : X ⟶ (L.quotientFieldBorel D m hm K).object,
      b ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion = a) ↔
    a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) =
    toUnit X ≫ L.quotientFieldFlagClassEquiv D m hm K _ bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) := by
  rw [L.quotientFieldFlagBaseClass_orbit,
    L.quotientFieldFlagBaseClass_classifier,
    L.quotientFieldFiniteFlagBasepoint_natural]
  have h := (L.quotientFieldBorelFlagFamily_lift_iff D m hm K bs0
      (a ≫ L.quotientFieldAmbientConnectedInclusion D m hm K)).trans
    (L.quotientFieldFlagOrbitFamily_same_iff D m hm K _ bs0
      (L.quotientFieldBorelFlag_ordered D m hm K) false _)
  rw [← Category.assoc]
  apply Iff.trans ?_ h
  letI : Mono (L.quotientFieldAmbientConnectedInclusion D m hm K) := by
    letI := L.quotientFieldAmbientConnectedInclusion_closed D m hm K
    exact Over.mono_of_mono_left _
  let iB : (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldAmbientConnectedObject D m hm K :=
    (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  change (∃! b, b ≫ iB = a) ↔ _
  have hi : iB ≫ L.quotientFieldAmbientConnectedInclusion D m hm K =
      (L.quotientFieldBorel D m hm K).inclusion :=
    L.quotientFieldBorelInAmbientConnected_triangle D m hm K
  have hcomp (b : X ⟶ (L.quotientFieldBorel D m hm K).object) :
      (b ≫ iB) ≫ L.quotientFieldAmbientConnectedInclusion D m hm K =
        b ≫ (L.quotientFieldBorel D m hm K).inclusion :=
    (Category.assoc _ _ _).trans (congrArg (fun z => b ≫ z) hi)
  constructor
  · rintro ⟨b,hb,hu⟩
    refine ⟨b,(hcomp b).symm.trans (congrArg
      (fun z => z ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) hb),?_⟩
    intro c hc
    apply hu
    exact (cancel_mono (L.quotientFieldAmbientConnectedInclusion D m hm K)).mp
      ((hcomp c).trans hc)
  · rintro ⟨b,hb,hu⟩
    have hh : b ≫ iB = a :=
      (cancel_mono (L.quotientFieldAmbientConnectedInclusion D m hm K)).mp
        ((hcomp b).trans hb)
    refine ⟨b,hh,?_⟩
    intro c hc
    apply hu
    exact (hcomp c).symm.trans (congrArg
      (fun z => z ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) hc)

omit s bs hs in
/-- Same chosen Borel is isomorphic to the entire H-orbit base-class fibre. -/
def quotientFieldBorelFlagHStabilizerIso
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) : (L.quotientFieldBorel D m hm K).object ≅ L.quotientFieldFlagStabilizerFibre D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) := by
  let q := L.quotientFieldFlagBaseClass D m hm K _ bs0
    (L.quotientFieldBorelFlag_ordered D m hm K)
  let iB : (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldAmbientConnectedObject D m hm K :=
    (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  let iS := L.quotientFieldFlagStabilizerInclusion D m hm K _ bs0 q
  letI : IsClosedImmersion iB.left := (L.quotientFieldBorelInAmbientConnected D m hm K).closed
  letI : Mono iB := Over.mono_of_mono_left _
  letI : Mono iS := L.quotientFieldFlagStabilizer_mono D m hm K _ bs0 q
  have hB := (L.quotientFieldBorelFlagH_lift_iff D m hm K bs0 iB).mp
    ⟨𝟙 _,Category.id_comp _,fun c hc => (cancel_mono iB).mp (hc.trans (Category.id_comp _).symm)⟩
  let u := pullback.lift iB (toUnit _) hB
  have hS : iS ≫ L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false q =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K _ bs0 q := by
    exact pullback.condition.trans (congrArg (fun z => z ≫
      L.quotientFieldFlagClassEquiv D m hm K _ bs0 q) (Subsingleton.elim _ _))
  have hv := (L.quotientFieldBorelFlagH_lift_iff D m hm K bs0 iS).mpr hS
  exact SubspaceGraphChart.incidenceIsoOfProjections u hv.choose iB iS
    (pullback.lift_fst _ _ _) hv.choose_spec.1

omit s bs hs in
/-- Both entire forward/inverse H-inclusion triangles for the same chosen Borel. -/
theorem quotientFieldBorelFlagHStabilizerIso_projections
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0).hom ≫ L.quotientFieldFlagStabilizerInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) =
      (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ∧
    (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0).inv ≫
      (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion = L.quotientFieldFlagStabilizerInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) := by
  constructor
  · exact pullback.lift_fst _ _ _
  · exact SubspaceGraphChart.wholeIso_inverse_inclusion _ _ _ (pullback.lift_fst _ _ _)

omit s bs hs in
/-- Exact OLD ambient inclusion is retained after the whole chosen-Borel H-fibre comparison. -/
theorem quotientFieldBorelFlagHStabilizerIso_ambient_triangle
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0).hom ≫
      (L.quotientFieldFlagStabilizerInclusion D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K)) ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) =
    (L.quotientFieldBorel D m hm K).inclusion := by
  rw [← Category.assoc,
    (L.quotientFieldBorelFlagHStabilizerIso_projections D m hm K bs0).1]
  exact L.quotientFieldBorelInAmbientConnected_triangle D m hm K

omit hs in
/-- The entire Scheme pullback is isomorphic to H times the whole stabilizer fibre. -/
def quotientFieldFlagOrbitKernelPairSchemeIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldAmbientConnectedObject D m hm K ⊗
      L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≅
    pullback (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left :=
  (L.quotientFieldFlagOrbitKernelPair_scheme_square D m hm K s bs q).isoPullback

omit hs in
/-- Both forward and reverse projections of the Scheme kernel pair. -/
theorem quotientFieldFlagOrbitKernelPairSchemeIso_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q).hom ≫ pullback.fst _ _ =
      (fst (L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left ∧
    (L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q).hom ≫ pullback.snd _ _ =
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).left ∧
    (L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q).inv ≫
      (fst (L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left = pullback.fst _ _ ∧
    (L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q).inv ≫
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).left =
      pullback.snd _ _ := by
  let h := L.quotientFieldFlagOrbitKernelPair_scheme_square D m hm K s bs q
  exact ⟨h.isoPullback_hom_fst,h.isoPullback_hom_snd,h.isoPullback_inv_fst,h.isoPullback_inv_snd⟩

omit s bs hs in
/-- Both whole chosen-Borel comparison arrows are group maps of the structures. -/
theorem quotientFieldBorelFlagHStabilizerIso_group
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K)) :
    letI := L.quotientFieldFlagStabilizerGroup D m hm K _ bs0
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))
    IsMonHom (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0).hom ∧
    IsMonHom (L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0).inv := by
  let q := L.quotientFieldFlagBaseClass D m hm K _ bs0
    (L.quotientFieldBorelFlag_ordered D m hm K)
  let iS := L.quotientFieldFlagStabilizerInclusion D m hm K _ bs0 q
  let iB : (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldAmbientConnectedObject D m hm K :=
    (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
  let e := L.quotientFieldBorelFlagHStabilizerIso D m hm K bs0
  letI := L.quotientFieldFlagStabilizerGroup D m hm K _ bs0 q
  letI : Mono iS := L.quotientFieldFlagStabilizer_mono D m hm K _ bs0 q
  letI : IsMonHom iS := L.quotientFieldFlagStabilizer_group D m hm K _ bs0 q
  letI : IsMonHom iB := (L.quotientFieldBorelInAmbientConnected D m hm K).group_hom
  letI : IsMonHom e.hom := GroupSchemeKernel.factor_isMonHom iS iB e.hom
    (L.quotientFieldBorelFlagHStabilizerIso_projections D m hm K bs0).1
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _⟩

end LocalDensityMass.BasedLattice
