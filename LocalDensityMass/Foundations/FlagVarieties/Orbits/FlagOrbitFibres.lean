import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitFlat

/-! Whole fibres of the orbit projection, with the stabilizer. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.OrbitFibreTranslation
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {G S Y T : Over B} [GrpObj G]
  (j : S ⟶ G) [Mono j] (f : G ⟶ Y)
  (r : G ⊗ S ⟶ G)
  (hr : r = (fst G S) * (snd G S ≫ j))
  (hf : r ≫ f = fst G S ≫ f)
  (hF : ∀ (X : Over B) (x y : X ⟶ G), x ≫ f = y ≫ f →
    ∃! s : X ⟶ S, s ≫ j = x⁻¹ * y)
  (a : T ⟶ G)

/-- Right multiplication maps the entire pulled-back stabilizer into the fibre. -/
def toFibre : T ⊗ S ⟶ pullback f (a ≫ f) :=
  pullback.lift (lift (fst T S ≫ a) (snd T S) ≫ r) (fst T S) (by
    rw [Category.assoc,hf,← Category.assoc,lift_fst,Category.assoc])

include hr in
theorem toFibre_projections :
    toFibre f r hf a ≫ pullback.fst _ _ = (fst T S ≫ a) * (snd T S ≫ j) ∧
    toFibre f r hf a ≫ pullback.snd _ _ = fst T S := by
  constructor
  · rw [toFibre,pullback.lift_fst,hr,MonObj.comp_mul,← Category.assoc,
      lift_fst,lift_snd]
  · exact pullback.lift_snd _ _ _

/-- The entire universal fibre has its unique inverse-difference lift. -/
def differenceLift : pullback f (a ≫ f) ⟶ S :=
  (hF _ (pullback.snd f (a ≫ f) ≫ a) (pullback.fst f (a ≫ f))
    (by rw [Category.assoc,pullback.condition])).choose

theorem differenceLift_inclusion : differenceLift j f hF a ≫ j =
    (pullback.snd f (a ≫ f) ≫ a)⁻¹ * pullback.fst f (a ≫ f) :=
  (hF _ _ _ (by rw [Category.assoc,pullback.condition])).choose_spec.1

/-- Both whole inverse equations hold over an arbitrary receiving Scheme. -/
def iso : T ⊗ S ≅ pullback f (a ≫ f) where
  hom := toFibre f r hf a
  inv := lift (pullback.snd f (a ≫ f)) (differenceLift j f hF a)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,(toFibre_projections j f r hr hf a).2,
        Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.id_comp,Category.assoc,Category.assoc,lift_snd_assoc,
        differenceLift_inclusion,MonObj.comp_mul,GrpObj.comp_inv,
        ← Category.assoc,
        (toFibre_projections j f r hr hf a).1,
        (toFibre_projections j f r hr hf a).2]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,(toFibre_projections j f r hr hf a).1,MonObj.comp_mul]
      simp only [← Category.assoc,lift_fst,lift_snd,differenceLift_inclusion,
        Category.id_comp]
      exact mul_inv_cancel_left _ _
    · simp only [Category.assoc,(toFibre_projections j f r hr hf a).2,lift_fst,
        Category.id_comp]

include hr in
/-- All four projection triangles include the whole inverse-difference equation. -/
theorem iso_projections :
    (iso j f r hr hf hF a).hom ≫ pullback.fst _ _ =
      (fst T S ≫ a) * (snd T S ≫ j) ∧
    (iso j f r hr hf hF a).hom ≫ pullback.snd _ _ = fst T S ∧
    (iso j f r hr hf hF a).inv ≫ fst T S = pullback.snd _ _ ∧
    (iso j f r hr hf hF a).inv ≫ (snd T S ≫ j) =
      (pullback.snd f (a ≫ f) ≫ a)⁻¹ * pullback.fst f (a ≫ f) := by
  refine ⟨(toFibre_projections j f r hr hf a).1,
    (toFibre_projections j f r hr hf a).2,lift_fst _ _,?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ j) (lift_snd _ _)).trans
      (differenceLift_inclusion j f hF a))

/-- The same whole isomorphism targets a specified test, using its lift equation. -/
def isoOfLift (y : T ⟶ Y) (ha : a ≫ f = y) : T ⊗ S ≅ pullback f y :=
  iso j f r hr hf hF a ≪≫ pullback.congrHom rfl ha

/-- Whole Scheme pullbacks retain the two fibre projections. -/
def schemeIsoOfLift (y : T ⟶ Y) (ha : a ≫ f = y) :
    (T ⊗ S).left ≅ pullback f.left y.left := by
  have h := iso_projections j f r hr hf hF a
  have hc : (lift (fst T S ≫ a) (snd T S) ≫ r) ≫ f = fst T S ≫ y := by
    rw [Category.assoc,hf,← Category.assoc,lift_fst,Category.assoc,ha]
  have he1 : (isoOfLift j f r hr hf hF a y ha).hom ≫ pullback.fst f y =
      lift (fst T S ≫ a) (snd T S) ≫ r := by
    simp only [isoOfLift,Iso.trans_hom,Category.assoc,pullback.congrHom_hom,
      pullback.lift_fst,Category.comp_id]
    exact pullback.lift_fst _ _ _
  have he2 : (isoOfLift j f r hr hf hF a y ha).hom ≫ pullback.snd f y = fst T S := by
    simp only [isoOfLift,Iso.trans_hom,Category.assoc,pullback.congrHom_hom,
      pullback.lift_snd,Category.comp_id]
    exact h.2.1
  exact ((IsPullback.of_iso_pullback ⟨hc⟩
    (isoOfLift j f r hr hf hF a y ha) he1 he2).map (Over.forget B)).isoPullback

/-- Both Scheme inverse maps retain all four projection triangles. -/
theorem schemeIsoOfLift_projections (y : T ⟶ Y) (ha : a ≫ f = y) :
    (schemeIsoOfLift j f r hr hf hF a y ha).hom ≫ pullback.fst _ _ =
      (lift (fst T S ≫ a) (snd T S) ≫ r).left ∧
    (schemeIsoOfLift j f r hr hf hF a y ha).hom ≫ pullback.snd _ _ = (fst T S).left ∧
    (schemeIsoOfLift j f r hr hf hF a y ha).inv ≫ (fst T S).left = pullback.snd _ _ ∧
    (schemeIsoOfLift j f r hr hf hF a y ha).inv ≫
      (lift (fst T S ≫ a) (snd T S) ≫ r).left = pullback.fst _ _ := by
  dsimp only [schemeIsoOfLift]
  exact ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_snd _,IsPullback.isoPullback_inv_fst _⟩

/-- This is an isomorphism over the receiving Scheme to the stabilizer base change. -/
def baseChangeIsoOfLift (y : T ⟶ Y) (ha : a ≫ f = y) :
    (Over.pullback T.hom).obj S ≅ Over.mk (pullback.snd f.left y.left) := by
  let e := pullbackSymmetry S.hom T.hom ≪≫ schemeIsoOfLift j f r hr hf hF a y ha
  exact Over.isoMk e (by
    change e.hom ≫ pullback.snd f.left y.left = pullback.snd S.hom T.hom
    rw [Iso.trans_hom,Category.assoc,(schemeIsoOfLift_projections j f r hr hf hF a y ha).2.1]
    exact pullbackSymmetry_hom_comp_fst _ _)

end LocalDensityMass.OrbitFibreTranslation

namespace LocalDensityMass.ClosedPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {B : Scheme.{u}} {G Y : Over B}

/-- Every algebraically closed field test lifts under a finite-type surjection.
The lift is a whole morphism. The target and base-need not be affine. -/
theorem geometric_lift (f : G ⟶ Y) [Surjective f.left] [LocallyOfFiniteType f.left]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (d : NaiveOrthogonal.Base (A := Ω) ⟶ B) (y : Over.mk d ⟶ Y) :
    ∃ a : Over.mk d ⟶ G, a ≫ f = y := by
  let W := pullback f.left y.left
  let v : W ⟶ NaiveOrthogonal.Base (A := Ω) := pullback.snd f.left y.left
  letI : LocallyOfFiniteType v := by dsimp [v]; infer_instance
  have hn : IsLocalRing.closedPoint Ω ∈ Set.range v := by
    dsimp [v]
    rw [Scheme.Pullback.range_snd,Set.range_eq_univ.mpr f.left.surjective]
    exact Set.mem_univ _
  obtain ⟨w,hw⟩ := hn
  letI : Nonempty W := ⟨w⟩
  letI : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace v
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set W).Nonempty) isOpen_univ.isLocallyClosed
  let b := pointOfClosedPoint v z hz
  have hb : b ≫ v = 𝟙 _ := pointOfClosedPoint_comp v z hz
  have he : (b ≫ pullback.fst f.left y.left) ≫ f.left = y.left := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hb,Category.id_comp]
  refine ⟨Over.homMk (b ≫ pullback.fst f.left y.left) ?_,Over.OverMorphism.ext he⟩
  rw [← f.w,← Category.assoc,he,y.w]

end LocalDensityMass.ClosedPoints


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

/-- Equality under the projection has the unique same whole stabilizer difference. -/
theorem quotientFieldFlagOrbitProjection_difference
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a b : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (h : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q =
      b ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q) :
    ∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a⁻¹*b := by
  apply L.quotientFieldFlagOrbit_unique_difference D m hm K s bs q
  have hh := congrArg (fun z => z ≫
    L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) h
  simpa only [Category.assoc,quotientFieldFlagOrbitProjection_inclusion] using hh

/-- An arbitrary test with a specified lift has its entire fibre. -/
def quotientFieldFlagOrbitFibreIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (y : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y) :
    (X ⊗ L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≅
      pullback (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  exact OrbitFibreTranslation.schemeIsoOfLift
    (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)
    (L.quotientFieldFlagOrbitProjection D m hm K s bs q)
    (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q))
    rfl (L.quotientFieldFlagOrbitProjection_right_invariant D m hm K s bs q)
    (fun T a b => L.quotientFieldFlagOrbitProjection_difference D m hm K s bs q a b) a y ha

/-- The whole fibre is isomorphic OVER the receiving Scheme to the same stabilizer base change. -/
def quotientFieldFlagOrbitFibreOverIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (y : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y) :
    (Over.pullback X.hom).obj (L.quotientFieldFlagStabilizerFibre D m hm K s bs q) ≅
      Over.mk (pullback.snd (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  exact OrbitFibreTranslation.baseChangeIsoOfLift
    (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)
    (L.quotientFieldFlagOrbitProjection D m hm K s bs q)
    (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q))
    rfl (L.quotientFieldFlagOrbitProjection_right_invariant D m hm K s bs q)
    (fun T a b => L.quotientFieldFlagOrbitProjection_difference D m hm K s bs q a b) a y ha

/-- The fibre comparison survives every further Scheme base change. -/
def quotientFieldFlagOrbitFibreFurtherBaseChangeIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (y : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y)
    {T : Scheme.{u}} (b : T ⟶ X.left) :
    (Over.pullback b).obj ((Over.pullback X.hom).obj
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)) ≅
    (Over.pullback b).obj (Over.mk (pullback.snd
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left)) :=
  (Over.pullback b).mapIso (L.quotientFieldFlagOrbitFibreOverIso D m hm K s bs q a y ha)

/-- Whole fibre dimension equals that of the same pulled-back whole stabilizer. -/
theorem quotientFieldFlagOrbitFibre_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (y : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y) :
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) =
    topologicalKrullDim ((Over.pullback X.hom).obj
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left := by
  let e := L.quotientFieldFlagOrbitFibreOverIso D m hm K s bs q a y ha
  exact (e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom.left).symm

/-- Every algebraically closed field test, including field extensions, has a whole H lift. -/
theorem quotientFieldFlagOrbitProjection_geometric_lift
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (d : NaiveOrthogonal.Base (A := Ω) ⟶ NaiveOrthogonal.Base (A := K))
    (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    ∃ a : Over.mk d ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y := by
  letI := L.quotientFieldFlagOrbitProjection_surjective D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_locallyFiniteType D m hm K s bs q
  exact ClosedPoints.geometric_lift _ d y

/-- Every geometric fibre is actually the scalar extension of the whole stabilizer. -/
theorem quotientFieldFlagOrbitGeometricFibre_exists_iso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (d : NaiveOrthogonal.Base (A := Ω) ⟶ NaiveOrthogonal.Base (A := K))
    (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    Nonempty ((Over.pullback d).obj (L.quotientFieldFlagStabilizerFibre D m hm K s bs q) ≅
      Over.mk (pullback.snd (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left)) := by
  obtain ⟨a,ha⟩ := L.quotientFieldFlagOrbitProjection_geometric_lift D m hm K s bs q d y
  exact ⟨L.quotientFieldFlagOrbitFibreOverIso D m hm K s bs q a y ha⟩

/-- Geometric fibre dimension uses the entire scalar stabilizer, with no smoothness premise. -/
theorem quotientFieldFlagOrbitGeometricFibre_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (d : NaiveOrthogonal.Base (A := Ω) ⟶ NaiveOrthogonal.Base (A := K))
    (y : Over.mk d ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) =
    topologicalKrullDim ((Over.pullback d).obj
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left := by
  obtain ⟨a,ha⟩ := L.quotientFieldFlagOrbitProjection_geometric_lift D m hm K s bs q d y
  exact L.quotientFieldFlagOrbitFibre_dimension D m hm K s bs q a y ha

/-- Every rational fibre is the same whole stabilizer as a Scheme. -/
def quotientFieldFlagOrbitRationalFibreIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left ≅
      pullback (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left := by
  let h := L.quotientFieldFlagOrbitProjection_point_lift D m hm K s bs q y
  exact (Over.forget _).mapIso (λ_ _).symm ≪≫
    L.quotientFieldFlagOrbitFibreIso D m hm K s bs q h.choose y h.choose_spec

/-- K-point fibres have the whole stabilizer dimension, without reduction. -/
theorem quotientFieldFlagOrbitRationalFibre_dimension
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    topologicalKrullDim (pullback (C := Scheme)
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left y.left) =
    topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K s bs q).left := by
  let e := L.quotientFieldFlagOrbitRationalFibreIso D m hm K s bs q y
  exact (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom).symm

/-- Both whole inverse equations hold for the rational fibre comparison. -/
theorem quotientFieldFlagOrbitRationalFibreIso_inverses
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    (L.quotientFieldFlagOrbitRationalFibreIso D m hm K s bs q y).hom ≫
      (L.quotientFieldFlagOrbitRationalFibreIso D m hm K s bs q y).inv = 𝟙 _ ∧
    (L.quotientFieldFlagOrbitRationalFibreIso D m hm K s bs q y).inv ≫
      (L.quotientFieldFlagOrbitRationalFibreIso D m hm K s bs q y).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- Every arbitrary receiving fibre retains the four projection triangles. -/
theorem quotientFieldFlagOrbitFibreIso_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (y : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = y) :
    let S := L.quotientFieldFlagStabilizerFibre D m hm K s bs q
    let j := L.quotientFieldFlagStabilizerInclusion D m hm K s bs q
    let r := RightInvariantAffine.action j
    let e := L.quotientFieldFlagOrbitFibreIso D m hm K s bs q a y ha
    e.hom ≫ pullback.fst _ _ = (lift (fst X S ≫ a) (snd X S) ≫ r).left ∧
    e.hom ≫ pullback.snd _ _ = (fst X S).left ∧
    e.inv ≫ (fst X S).left = pullback.snd _ _ ∧
    e.inv ≫ (lift (fst X S ≫ a) (snd X S) ≫ r).left = pullback.fst _ _ := by
  letI := L.quotientFieldFlagStabilizer_mono D m hm K s bs q
  exact OrbitFibreTranslation.schemeIsoOfLift_projections _ _ _ rfl
    (L.quotientFieldFlagOrbitProjection_right_invariant D m hm K s bs q)
    (fun T a b => L.quotientFieldFlagOrbitProjection_difference D m hm K s bs q a b) a y ha

end LocalDensityMass.BasedLattice
