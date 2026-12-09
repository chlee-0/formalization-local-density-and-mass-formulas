import LocalDensityMass.Geometry.Residual.ResidualClosedRepresentation
import LocalDensityMass.Foundations.FlagVarieties.Charts.FlagGraphChart
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SchemeFlagJointKernel

/-! The same chosen Borel's faithful coordinate representation and its DISTINCT
whole diagonal kernel. No old projection is replaced and no section is inferred. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.LoweringBasis
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {d N : ℕ} (b : Basis (Fin d) k V) (c : Basis (Fin N) k V)
local instance faithfulOldGLGroup : GrpObj (Unitriangular.glObject k d) := NaiveOrthogonal.groupObject 0
local instance faithfulNewGLGroup : GrpObj (Unitriangular.glObject k N) := NaiveOrthogonal.groupObject 0

/-- Regular basis change on the whole general linear Scheme. -/
def schemeConjugate : Unitriangular.glObject k d ⟶ Unitriangular.glObject k N :=
  (NaiveOrthogonal.schemePointsMulEquiv 0 _).symm
    (pointConjugate b c _ (NaiveOrthogonal.schemePointsMulEquiv 0 _ (𝟙 _)))

/-- Every Scheme test retains both changed arrays. -/
theorem schemeConjugate_points (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ Unitriangular.glObject k d) :
    NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ schemeConjugate b c) =
      pointConjugate b c _ (NaiveOrthogonal.schemePointsMulEquiv 0 X p) := by
  have he := (NaiveOrthogonal.schemeRepresented (0 : Matrix (Fin N) (Fin N) k)).homEquiv_comp p
    (schemeConjugate b c)
  change NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ schemeConjugate b c) =
    (NaiveOrthogonal.schemePointsMulEquiv 0 _ (schemeConjugate b c)).map 0
      (NaiveOrthogonal.globalPullback p) at he
  rw [schemeConjugate,MulEquiv.apply_symm_apply] at he
  refine he.trans ?_
  have hp := (NaiveOrthogonal.schemeRepresented (0 : Matrix (Fin d) (Fin d) k)).homEquiv_comp p (𝟙 _)
  change NaiveOrthogonal.schemePointsMulEquiv 0 X (p ≫ 𝟙 _) =
    (NaiveOrthogonal.schemePointsMulEquiv 0 _ (𝟙 _)).map 0 (NaiveOrthogonal.globalPullback p) at hp
  rw [Category.comp_id] at hp
  rw [hp]
  apply NaiveOrthogonal.Point.ext <;>
    exact (conjugate_map b c (NaiveOrthogonal.globalPullback p) _)

/-- Both regular inverses are literal reverse basis changes. -/
def schemeConjugateIso : Unitriangular.glObject k d ≅ Unitriangular.glObject k N where
  hom := schemeConjugate b c
  inv := schemeConjugate c b
  hom_inv_id := by
    apply (NaiveOrthogonal.schemePointsMulEquiv 0 _).injective
    rw [schemeConjugate_points]
    have h := schemeConjugate_points b c _ (𝟙 _)
    rw [Category.id_comp] at h
    rw [h,pointConjugate_reverse]
  inv_hom_id := by
    apply (NaiveOrthogonal.schemePointsMulEquiv 0 _).injective
    rw [schemeConjugate_points]
    have h := schemeConjugate_points c b _ (𝟙 _)
    rw [Category.id_comp] at h
    rw [h,pointConjugate_reverse]

end LocalDensityMass.LoweringBasis

namespace LocalDensityMass.TriangularCharacters
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  {d N : ℕ} (b : Basis (Fin d) k V) (c : Basis (Fin N) k V)
  (r : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    TriangularPoints.upper (arrays G b c r X p).matrix ∧
    TriangularPoints.upper (arrays G b c r X p).inverse)
local instance faithfulJointGroup : GrpObj (jointKernel G b c r ht).object := (jointKernel G b c r ht).group
local instance faithfulUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
local instance faithfulJointOldGLGroup : GrpObj (Unitriangular.glObject k d) := NaiveOrthogonal.groupObject 0
local instance faithfulJointNewGLGroup : GrpObj (Unitriangular.glObject k N) := NaiveOrthogonal.groupObject 0

/-- The entire UT factor retains the faithful inclusion triangle. -/
theorem jointUnitriangularMorphism_triangle :
    jointUnitriangularMorphism G b c r ht ≫ Unitriangular.inclusion k N =
      ((jointKernel G b c r ht).inclusion ≫ r.morphism) ≫ (LoweringBasis.schemeConjugateIso b c).hom := by
  apply (NaiveOrthogonal.schemePointsMulEquiv 0 _).injective
  rw [Unitriangular.inclusion_points]
  have he := jointUnitriangularMorphism_points G b c r ht _ (𝟙 _)
  rw [Category.id_comp] at he
  rw [he]
  change _ = NaiveOrthogonal.schemePointsMulEquiv 0 _
    (((jointKernel G b c r ht).inclusion ≫ r.morphism) ≫ LoweringBasis.schemeConjugate b c)
  rw [LoweringBasis.schemeConjugate_points]
  rfl

/-- A genuinely CLOSED representation makes its whole joint-kernel factor closed.
No test or kernel reducedness is used. -/
theorem jointUnitriangularMorphism_closed [IsClosedImmersion r.morphism.left] :
    IsClosedImmersion (jointUnitriangularMorphism G b c r ht).left := by
  let := (jointKernel G b c r ht).closed
  let := Unitriangular.inclusion_closed k N
  have : IsClosedImmersion ((jointUnitriangularMorphism G b c r ht).left ≫
      (Unitriangular.inclusion k N).left) := by
    have he := congrArg (fun f => f.left) (jointUnitriangularMorphism_triangle G b c r ht)
    change (jointUnitriangularMorphism G b c r ht).left ≫ (Unitriangular.inclusion k N).left =
      ((jointKernel G b c r ht).inclusion.left ≫ r.morphism.left) ≫
        (LoweringBasis.schemeConjugateIso b c).hom.left at he
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (Unitriangular.inclusion k N).left

/-- The whole kernel satisfies the closed-group UT criterion. -/
theorem jointKernel_hasClosedGroupEmbedding [IsClosedImmersion r.morphism.left] :
    Unitriangular.HasClosedGroupEmbedding (jointKernel G b c r ht).object := by
  exact ⟨N,jointUnitriangularMorphism G b c r ht,
    jointUnitriangularMorphism_closed G b c r ht,
    jointUnitriangularMorphism_isMonHom G b c r ht⟩

end LocalDensityMass.TriangularCharacters

namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance faithfulCoordinateGroup : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing G)) :=
  AffineCoordinateModel.coordinateGroup k G
local instance faithfulCoordinateFinite : Algebra.FiniteType k (NaiveOrthogonal.globalRing G) :=
  AffineCoordinateModel.coordinateFinite k G
local instance faithfulCoordinateGL : GrpObj (AffineCoordinateModel.glObject k G) := NaiveOrthogonal.groupObject 0

/-- The existing rational coordinate representation is LITERALLY the closed map. -/
theorem coordinateRepresentation_morphism :
    (coordinateRepresentation k G).morphism = AffineCoordinateModel.glMorphism k G := by
  apply (cancel_epi (ComponentAffine.globalIso G).inv).mp
  apply (NaiveOrthogonal.affinePointsMulEquiv 0 _).injective
  change NaiveOrthogonal.affinePointsMulEquiv 0 _
    ((ComponentAffine.globalIso G).inv ≫ RationalCoaction.morphism G
      (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G))
      (AffineCoordinateModel.representation k G)) = _
  rw [RationalCoaction.morphism_points G _ (AffineCoordinateModel.coaction k G)
    (AffineCoordinateModel.representation k G) (fun _ _ _ _ => rfl)]
  apply Eq.trans _ (AffineCoordinateModel.glMorphism_points k G
    (NaiveOrthogonal.globalRing G) (ComponentAffine.globalIso G).inv).symm
  apply NaiveOrthogonal.Point.ext
  · rfl
  · change LinearMap.toMatrix _ _ (AffineFiniteCoordinate.action (k := k) _ _
      (AffineCoordinateModel.pointCoordinates k G _ ((ComponentAffine.globalIso G).inv)⁻¹)) =
      LinearMap.toMatrix _ _ (AffineFiniteCoordinate.action (k := k) _ _
        ((AffineCoordinateModel.pointCoordinates k G _ (ComponentAffine.globalIso G).inv)⁻¹))
    rw [map_inv]

/-- Coordinate faithfulness is whole CLOSED geometry, not field-point injection. -/
theorem coordinateRepresentation_closed :
    IsClosedImmersion (coordinateRepresentation k G).morphism.left := by
  rw [coordinateRepresentation_morphism]
  exact AffineCoordinateModel.glMorphism_closed k G

section StableFlag
variable {V : Type u} [AddCommGroup V] [Module k V]
  {d N : ℕ} (b : Basis (Fin d) k V) (c : Basis (Fin N) k V)
  (r : Representation G b) (s : List (Submodule k V))

omit [LocallyOfFiniteType G.hom] in
/-- A stable complete reference flag makes both arrays upper on every Scheme. -/
theorem stable_flag_arrays_upper
    (hs : ∀ W ∈ s, CoactionInvariants.Stable (coaction G b r) W)
    (hc : ∀ j : Fin N, Submodule.span k {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    TriangularPoints.upper (TriangularCharacters.arrays G b c r X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c r X p).inverse := by
  have hi : (𝟙 G) ∈ flagPointSubgroup G b r s G := by
    intro T _ _ a W hW dir z hz
    rw [Category.comp_id]
    apply (scalar_annihilators_iff_subspace_preserved G b r W T a).mp _ dir z hz
    exact fun e v φ => stable_scalar_annihilators G b r W (hs W hW) T a e v φ
  obtain ⟨i,hi,_⟩ := (flagPoint_lift_iff G b r s G (𝟙 G)).mpr hi
  have h := flag_arrays_upper G b c r s hc X (p ≫ i)
  rw [flag_arrays_restrict,Category.assoc,hi,Category.comp_id] at h
  exact h
end StableFlag

variable [IsAlgClosed k] [Smooth G.hom] [ConnectedSpace G.left]
  [Group.IsSolvable (𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ G)]

/-- Solvable source geometry supplies an complete adapted coordinate basis. -/
theorem solvable_coordinate_triangular_basis :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (AffineCoordinateModel.space k G),
      ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
        TriangularPoints.upper (TriangularCharacters.arrays G
          (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
          (coordinateRepresentation k G) X p).matrix ∧
        TriangularPoints.upper (TriangularCharacters.arrays G
          (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
          (coordinateRepresentation k G) X p).inverse := by
  let b := AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)
  let r := coordinateRepresentation k G
  let : Module.Finite k (AffineCoordinateModel.space k G) := Module.Finite.of_basis b
  obtain ⟨s,hs,hh,hl,hstable⟩ := solvable_character_flag G b r
  obtain ⟨N,c,hc⟩ := CompleteFlagBasis.basis_of_flag s
    (CompleteFlagBasis.chain_of_character _ _ hs) hh hl
  exact ⟨N,c,stable_flag_arrays_upper G b c r s hstable hc⟩

/-- Coordinate faithfulness makes the DISTINCT diagonal joint kernel
a CLOSED subgroup of UT, without a flag or embedding certificate. -/
theorem solvable_coordinate_closed_joint_kernel :
    ∃ N : ℕ, ∃ c : Basis (Fin N) k (AffineCoordinateModel.space k G),
    ∃ ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
      TriangularPoints.upper (TriangularCharacters.arrays G
        (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
        (coordinateRepresentation k G) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays G
        (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
        (coordinateRepresentation k G) X p).inverse,
      let J := TriangularCharacters.jointKernel G
        (AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing G)) c
        (coordinateRepresentation k G) ht
      letI := J.group
      Unitriangular.HasClosedGroupEmbedding J.object := by
  obtain ⟨N,c,ht⟩ := solvable_coordinate_triangular_basis G
  let := coordinateRepresentation_closed G
  exact ⟨N,c,ht,TriangularCharacters.jointKernel_hasClosedGroupEmbedding G _ c _ ht⟩

end LocalDensityMass.SchemeLinear

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "B" => BorelSubgroup.Candidate.object (B0)
local instance faithfulBorelFinite : LocallyOfFiniteType (B).hom := by
  rw [← (B0).inclusion.w]
  infer_instance
local instance faithfulBorelSolvable : Group.IsSolvable
    (𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ B) := (B0).series.points _
local instance faithfulBorelCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing B)) :=
  AffineCoordinateModel.coordinateGroup K B
local instance faithfulBorelCoordinateFinite : Algebra.FiniteType K (NaiveOrthogonal.globalRing B) :=
  AffineCoordinateModel.coordinateFinite K B
local notation "bF" => AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing B)

/-- Same chosen Borel's faithful coordinate representation. The old Chevalley representation stays unchanged. -/
def quotientFieldBorelFaithfulRepresentation : SchemeLinear.Representation B bF :=
  SchemeLinear.coordinateRepresentation K B

/-- The source supplies whole closedness internally. -/
theorem quotientFieldBorelFaithfulRepresentation_closed :
    IsClosedImmersion (L.quotientFieldBorelFaithfulRepresentation D m hm K).morphism.left :=
  SchemeLinear.coordinateRepresentation_closed B

/-- Every scalar operator is the coordinate action. -/
theorem quotientFieldBorelFaithfulRepresentation_operators
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶ B) :
    SchemeLinear.operators B bF (L.quotientFieldBorelFaithfulRepresentation D m hm K) T p =
      AffineCoordinateModel.representation K B T p :=
  SchemeLinear.coordinateRepresentation_operators K B T p

/-- No scalar receiver needs to be reduced, nonzero or a field for faithfulness. -/
theorem quotientFieldBorelFaithfulRepresentation_faithful
    (T : Type u) [CommRing T] [Algebra K T] :
    Function.Injective (SchemeLinear.operators B bF
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) T) :=
  SchemeLinear.coordinateRepresentation_operators_injective K B T

section FaithfulKernel
variable {N : ℕ} (c : Basis (Fin N) K (AffineCoordinateModel.space K (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))))
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K))),
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)) (AffineFiniteCoordinate.basis (k := K) (NaiveOrthogonal.globalRing (BorelSubgroup.Candidate.object (L.quotientFieldBorel D m hm K)))) c
      (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse)

/-- DISTINCT whole joint kernel of the faithful coordinate representation. -/
def quotientFieldBorelFaithfulJointKernel : WholeCharacterIntersection.Stage B :=
  TriangularCharacters.jointKernel B bF c
    (L.quotientFieldBorelFaithfulRepresentation D m hm K) ht
local instance faithfulJointTargetGroup : GrpObj
    (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).object :=
  (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).group
local instance faithfulUpperUnitriangularGroup : GrpObj (Unitriangular.object K N) :=
  Unitriangular.groupObject K N
local instance faithfulGLGroup : GrpObj
    (Unitriangular.glObject K (AffineFiniteCoordinate.dimension (k := K) (NaiveOrthogonal.globalRing B))) :=
  NaiveOrthogonal.groupObject 0

/-- Existing UT map for this DISTINCT faithful whole kernel. -/
def quotientFieldBorelFaithfulJointUnitriangularMorphism :
    (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).object ⟶ Unitriangular.object K N :=
  TriangularCharacters.jointUnitriangularMorphism B bF c
    (L.quotientFieldBorelFaithfulRepresentation D m hm K) ht

theorem quotientFieldBorelFaithfulJointUnitriangularMorphism_group :
    IsMonHom (L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht) :=
  TriangularCharacters.jointUnitriangularMorphism_isMonHom B bF c _ ht

/-- Same source gives whole CLOSEDness internally, without kernel reduction. -/
theorem quotientFieldBorelFaithfulJointUnitriangularMorphism_closed :
    IsClosedImmersion (L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht).left := by
  let := L.quotientFieldBorelFaithfulRepresentation_closed D m hm K
  exact TriangularCharacters.jointUnitriangularMorphism_closed B bF c _ ht

/-- Exact kernel/representation inclusion triangle after regular basis change. -/
theorem quotientFieldBorelFaithfulJointUnitriangularMorphism_triangle :
    L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht ≫
      Unitriangular.inclusion K N =
      ((L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).inclusion ≫
        (L.quotientFieldBorelFaithfulRepresentation D m hm K).morphism) ≫
          (LoweringBasis.schemeConjugateIso bF c).hom :=
  TriangularCharacters.jointUnitriangularMorphism_triangle B bF c _ ht

/-- Every Scheme has the exact UNIQUE whole lift, including nilpotent and empty tests. -/
theorem quotientFieldBorelFaithfulJointKernel_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B) :
    (∃! q : X ⟶ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).object,
      q ≫ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).inclusion = p) ↔
      ∀ i : Fin N, (TriangularCharacters.arrays B bF c
        (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix i i = 1 :=
  TriangularCharacters.jointKernel_lift_iff B bF c _ ht X p

/-- Both faithful arrays are retained on every Scheme test. -/
theorem quotientFieldBorelFaithfulJointUnitriangularMorphism_points
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).object) :
    (Unitriangular.schemePointsMulEquiv K N X
      (q ≫ L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht)).val =
      TriangularCharacters.arrays B bF c (L.quotientFieldBorelFaithfulRepresentation D m hm K) X
        (q ≫ (L.quotientFieldBorelFaithfulJointKernel D m hm K c ht).inclusion) :=
  congrArg Subtype.val (TriangularCharacters.jointUnitriangularMorphism_points B bF c _ ht X q)
end FaithfulKernel

/-- Same chosen Borel supplies its faithful adapted basis and DISTINCT whole
joint diagonal kernel, with a CLOSED UT group embedding. -/
theorem quotientFieldBorelFaithfulTriangularKernel_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (AffineCoordinateModel.space K B),
    ∃ ht : ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ B),
      TriangularPoints.upper (TriangularCharacters.arrays B bF c
        (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).matrix ∧
      TriangularPoints.upper (TriangularCharacters.arrays B bF c
        (L.quotientFieldBorelFaithfulRepresentation D m hm K) X p).inverse,
      let J := L.quotientFieldBorelFaithfulJointKernel D m hm K c ht
      letI := J.group
      letI := Unitriangular.groupObject K N
      let f := L.quotientFieldBorelFaithfulJointUnitriangularMorphism D m hm K c ht
      IsClosedImmersion f.left ∧ IsMonHom f ∧
      f ≫ Unitriangular.inclusion K N =
        (J.inclusion ≫ (L.quotientFieldBorelFaithfulRepresentation D m hm K).morphism) ≫
          (LoweringBasis.schemeConjugateIso bF c).hom := by
  obtain ⟨N,c,ht⟩ := SchemeLinear.solvable_coordinate_triangular_basis B
  exact ⟨N,c,ht,L.quotientFieldBorelFaithfulJointUnitriangularMorphism_closed D m hm K c ht,
    L.quotientFieldBorelFaithfulJointUnitriangularMorphism_group D m hm K c ht,
    L.quotientFieldBorelFaithfulJointUnitriangularMorphism_triangle D m hm K c ht⟩

end LocalDensityMass.BasedLattice
