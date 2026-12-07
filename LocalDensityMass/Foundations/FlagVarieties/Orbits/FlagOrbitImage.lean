import LocalDensityMass.Foundations.FlagVarieties.Families.FlagClosedPoints

/-! Rational lifting into whole images, with no affine-target assumption.
Local closedness of the resulting orbit images remains a separate obligation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
universe u
namespace LocalDensityMass.ClosedPoints
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K] [IsAlgClosed K]
  {X Y : Over (NaiveOrthogonal.Base (A := K))} [LocallyOfFiniteType X.hom]
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))

/-- A rational point in the image has a whole rational lift.
The pullback over that point supplies a closed K-point; neither scheme is assumed affine. -/
theorem point_lift (f : X ⟶ Y) (p : P ⟶ Y)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ Set.range f.left) :
    ∃ q : P ⟶ X, q ≫ f = p := by
  have hf : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [f.w]; infer_instance
    exact locallyOfFiniteType_of_comp f.left Y.hom
  let B := pullback f.left p.left
  let v : B ⟶ NaiveOrthogonal.Base (A := K) := pullback.snd f.left p.left
  have hv : LocallyOfFiniteType v := by dsimp [v]; infer_instance
  have hb : IsLocalRing.closedPoint K ∈ Set.range v := by
    change IsLocalRing.closedPoint K ∈ Set.range (pullback.snd f.left p.left)
    rw [Scheme.Pullback.range_snd]
    exact hp
  obtain ⟨z,hz⟩ := hb
  letI : Nonempty B := ⟨z⟩
  letI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace v
  obtain ⟨b,_,hbc⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty) isOpen_univ.isLocallyClosed
  let a := pointOfClosedPoint v b hbc
  have ha : a ≫ v = 𝟙 _ := pointOfClosedPoint_comp v b hbc
  have heq : (a ≫ pullback.fst f.left p.left) ≫ f.left = p.left := by
    rw [Category.assoc,pullback.condition,← Category.assoc,ha,Category.id_comp]
  refine ⟨Over.homMk (a ≫ pullback.fst f.left p.left) ?_,?_⟩
  · rw [← f.w,← Category.assoc,heq,p.w]
  · exact Over.OverMorphism.ext heq

/-- Image membership is exactly existence of a whole rational lift. -/
theorem point_image_iff (f : X ⟶ Y) (p : P ⟶ Y) :
    p.left (IsLocalRing.closedPoint K) ∈ Set.range f.left ↔
      ∃ q : P ⟶ X, q ≫ f = p := by
  constructor
  · exact point_lift f p
  · rintro ⟨q,rfl⟩
    exact ⟨q.left (IsLocalRing.closedPoint K),rfl⟩

end LocalDensityMass.ClosedPoints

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


local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))


/-- The whole orbit map of same H at every represented family class. -/
def quotientFieldFlagClosedOrbitMap (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    L.quotientFieldAmbientConnectedObject D m hm K ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  lift (L.quotientFieldAmbientConnectedInclusion D m hm K)
    (toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s d

/-- Literal rational tests of the whole map are the OLD derived class operators. -/
theorem quotientFieldFlagClosedOrbitMap_tests (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := P))
    (g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    g ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q =
      L.quotientFieldFlagClassEquiv D m hm K s bs
        (L.quotientFieldFlagClassTransform D m hm K s bs d
          (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q) := by
  rw [L.quotientFieldFlagClassTransform_classifier D m hm K s bs]
  simp only [quotientFieldFlagClosedOrbitMap,← Category.assoc,
    comp_lift,comp_toUnit,toUnit_unit,Category.id_comp]

/-- The orbit map is locally of finite type. No target affineness is used. -/
theorem quotientFieldFlagClosedOrbitMap_locallyFiniteType (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    LocallyOfFiniteType (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left := by
  have : LocallyOfFiniteType
      ((L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left ≫
        (L.quotientFieldFiniteFlagSpace D m hm K s).hom) := by
    rw [(L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).w]
    exact (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  exact locallyOfFiniteType_of_comp
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left
    (L.quotientFieldFiniteFlagSpace D m hm K s).hom

/-- Closed points in the whole image are EXACTLY rational class transforms.
The lift is a whole Over-morphism, not merely a chosen point. -/
theorem quotientFieldFlagClosedOrbitMap_image_iff_class (d : Bool)
    (q r : L.quotientFieldFlagClass D m hm K s (X := P)) :
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left ↔
    ∃ g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      L.quotientFieldFlagClassTransform D m hm K s bs d
        (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) q = r := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  rw [L.quotientFieldFlagClosedPointEquiv_value D m hm K s bs,
    ClosedPoints.point_image_iff]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,(L.quotientFieldFlagClassEquiv D m hm K s bs).injective ?_⟩
    rw [← L.quotientFieldFlagClosedOrbitMap_tests D m hm K s bs,hg]
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    rw [L.quotientFieldFlagClosedOrbitMap_tests D m hm K s bs,hg]

/-- Correct closed-point H(K)-orbit membership IFF the same whole orbit-map image. -/
theorem quotientFieldFlagClosedOrbitMap_image_iff_orbit
    (q r : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs r).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left ↔
    L.quotientFieldFlagClosedPointEquiv D m hm K s bs r ∈
      MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  exact (L.quotientFieldFlagClosedOrbitMap_image_iff_class D m hm K s bs false q r).trans
    (L.quotientFieldFlagClosedOrbit_iff_class D m hm K s bs q r).symm

/-- The orbit is precisely the preimage of the whole image in the CLOSED subspace. -/
theorem quotientFieldFlagClosedOrbitMap_closed_preimage
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
    Subtype.val ⁻¹' Set.range
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  ext x
  obtain ⟨r,rfl⟩ := (L.quotientFieldFlagClosedPointEquiv D m hm K s bs).surjective x
  exact (L.quotientFieldFlagClosedOrbitMap_image_iff_orbit D m hm K s bs q r).symm

/-- Whole image membership of raw family closed points retains both stage Isos/triangles. -/
theorem quotientFieldFlagClosedOrbitMap_image_iff_whole
    (F0 G0 : L.quotientFieldFlagFamily D m hm K s (X := P)) :
    (L.quotientFieldFlagClosedPointEquiv D m hm K s bs
      (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) G0)).val ∈
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false
        (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0)).left ↔
    ∃ g : P ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      L.quotientFieldFlagSame D m hm K s
        (L.quotientFieldFlagTransformedUniversal D m hm K s bs false
          (g ≫ L.quotientFieldAmbientConnectedInclusion D m hm K) F0) G0 := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  exact (L.quotientFieldFlagClosedOrbitMap_image_iff_orbit D m hm K s bs
    (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) F0)
    (Quotient.mk (L.quotientFieldFlagSetoid D m hm K s) G0)).trans
      (L.quotientFieldFlagClosedOrbit_iff_whole D m hm K s bs F0 G0)

/-- Literal ambient image equality, retaining the intersection with CLOSED points. -/
theorem quotientFieldFlagClosedOrbitMap_closed_image
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    Subtype.val '' MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q) =
    Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left ∩
      closedPoints (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage D m hm K s bs,
    Set.image_preimage_eq_inter_range,Subtype.range_val]

/-- Whole orbit maps have the finite-presentation and quasi-compact properties. -/
theorem quotientFieldFlagClosedOrbitMap_geometry (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    LocallyOfFinitePresentation (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left ∧
    QuasiCompact (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := LocallyOfFiniteType.isLocallyNoetherian
    (L.quotientFieldAmbientConnectedObject D m hm K).hom
  letI : IsNoetherian (L.quotientFieldAmbientConnectedObject D m hm K).left := {}
  letI := L.quotientFieldFiniteFlag_locallyNoetherian D m hm K s
  letI := L.quotientFieldFlagClosedOrbitMap_locallyFiniteType D m hm K s bs d q
  exact ⟨(LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance,inferInstance⟩

/-- Chevalley applies to the entire nonaffine flag orbit image. -/
theorem quotientFieldFlagClosedOrbitMap_constructible (d : Bool)
    (q : L.quotientFieldFlagClass D m hm K s (X := P)) :
    IsConstructible (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left) := by
  letI := (L.quotientFieldFlagClosedOrbitMap_geometry D m hm K s bs d q).1
  letI := (L.quotientFieldFlagClosedOrbitMap_geometry D m hm K s bs d q).2
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  have h := (L.quotientFieldFlagClosedOrbitMap D m hm K s bs d q).left.isConstructible_image
    (IsConstructible.univ : IsConstructible (Set.univ : Set
      (L.quotientFieldAmbientConnectedObject D m hm K).left))
  simpa only [Set.image_univ] using h

/-- Whole-image local closedness implies rational-orbit local closedness.
The geometric premise remains explicit; constructibility alone does not discharge it. -/
theorem quotientFieldFlagClosedOrbitMap_locallyClosed
    (q : L.quotientFieldFlagClass D m hm K s (X := P))
    (h : IsLocallyClosed (Set.range
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left)) :
    letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
    IsLocallyClosed (MulAction.orbit (P ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldFlagClosedPointEquiv D m hm K s bs q)) := by
  letI := L.quotientFieldFlagClosedMulAction D m hm K s bs
  rw [L.quotientFieldFlagClosedOrbitMap_closed_preimage D m hm K s bs]
  exact h.preimage continuous_subtype_val

end LocalDensityMass.BasedLattice
