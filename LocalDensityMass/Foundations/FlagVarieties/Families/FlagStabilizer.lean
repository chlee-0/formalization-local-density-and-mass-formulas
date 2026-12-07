import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagStabilizer
import LocalDensityMass.Foundations.FlagVarieties.Families.PrescribedFlag

/-! The entire closed coefficient stabilizer of the same
Chevalley flag is the same Borel, including nilpotent scheme tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance flagStabilizerCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagStabilizerCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagStabilizerCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance flagStabilizerFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagStabilizerFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagStabilizerFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]

/-- Whole coefficient ideal of the flag. -/
def quotientFieldBorelFlagIdeal : Ideal
    (NaiveOrthogonal.globalRing ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))) :=
  SchemeLinear.flagIdeal _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelChevalleyFlag D m hm K)

/-- Entire closed coefficient scheme in same E. No radical is taken. -/
abbrev quotientFieldBorelFlagClosedObject :=
  SchemeLinear.flagClosedObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelChevalleyFlag D m hm K)

def quotientFieldBorelFlagClosedInclusion :
    L.quotientFieldBorelFlagClosedObject D m hm K ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm) :=
  SchemeLinear.flagClosedInclusion _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelChevalleyFlag D m hm K)

theorem quotientFieldBorelFlagClosedInclusion_closed :
    IsClosedImmersion (L.quotientFieldBorelFlagClosedInclusion D m hm K).left :=
  SchemeLinear.flagClosedInclusion_closed _ _ _ _

/-- Both-direction coefficient equations, for every scalar receiver. -/
def quotientFieldBorelFlagCoefficients
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) : Prop :=
  ∀ W ∈ L.quotientFieldBorelChevalleyFlag D m hm K,
    ∀ (d : Bool) (v : W) (φ : W.dualAnnihilator),
      FiniteCoordinateSubcomodule.slice φ.val
        (SchemeLinear.operators _ (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelLineRepresentation D m hm K) T
          (SchemeLinear.directionPoint _ p d) (1 ⊗ₜ[K] v.val)) = 0

/-- Stabilizing all members of same flag is exactly a Borel
lift. This is every commutative algebra, not just reduced/field receivers. -/
theorem quotientFieldBorelFlag_scalar_stabilizer
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelFlagCoefficients D m hm K T p ↔
    ∃! h : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = p := by
  constructor
  · intro hp
    have hline : L.quotientFieldBorelLine D m hm K ∈
        L.quotientFieldBorelChevalleyFlag D m hm K := by
      change _ ∈ ⊥ :: L.quotientFieldBorelLine D m hm K :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_self)
    obtain ⟨c,hc⟩ := SchemeLinear.tensor_line_of_annihilators
      (L.quotientFieldBorelLineVector D m hm K)
      (L.quotientFieldBorelLineVector_ne_zero D m hm K) T
      (SchemeLinear.operators _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) T p
        (1 ⊗ₜ[K] L.quotientFieldBorelLineVector D m hm K))
      (fun φ => hp _ hline false
        ⟨L.quotientFieldBorelLineVector D m hm K,Submodule.mem_span_singleton_self _⟩ φ)
    have hmatrix := RepresentationProjectiveOrbit.operator_pure_coordinates _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) T p _ c hc
    obtain ⟨a,ha⟩ := SchemeLinear.scheme_line_of_affine_line _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) _ T p c hmatrix
    apply (L.quotientFieldBorelLine_stabilizer_allScheme D m hm K
      (AffineEtaleReduction.affine (A := K) T) p).mp
    refine ⟨a,?_⟩
    change (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) _ p).matrix.mulVec
      (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) =
      a • PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K) at ha
    rwa [L.quotientFieldBorelProjectiveVector_scalar D m hm K] at ha
  · rintro ⟨h,rfl,_⟩ W hW d v φ
    have hz := SchemeLinear.stable_scalar_annihilators
      (L.quotientFieldBorel D m hm K).object
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelFlagRepresentation D m hm K) W
      (L.quotientFieldBorelChevalleyFlag_stable D m hm K W hW) T h d v φ
    change FiniteCoordinateSubcomodule.slice φ.val
      (SchemeLinear.operators _ (L.quotientFieldBorelLineBasis D m hm K)
        (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
          (L.quotientFieldBorel D m hm K).inclusion) T
        (SchemeLinear.directionPoint _ h d) (1 ⊗ₜ[K] v.val)) = 0 at hz
    rw [SchemeLinear.restrictRepresentation_operators] at hz
    have hd : SchemeLinear.directionPoint _ h d ≫ (L.quotientFieldBorel D m hm K).inclusion =
        SchemeLinear.directionPoint _ (h ≫ (L.quotientFieldBorel D m hm K).inclusion) d := by
      cases d <;> simp only [SchemeLinear.directionPoint,Bool.false_eq_true,if_false,if_true,
        GrpObj.inv_comp]
    rwa [hd] at hz

/-- Literal flag-ideal vanishing iff UNIQUE genuine Borel lift over ANY algebra. -/
theorem quotientFieldBorelFlagIdeal_scalar_iff
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelFlagIdeal D m hm K ≤ RingHom.ker
      (AffineEtaleReduction.coordinates _ (p ≫ (ComponentAffine.globalIso _).hom)).toRingHom ↔
    ∃! h : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = p :=
  (SchemeLinear.flagIdeal_le_ker_iff _ _ _ _ T p).trans
    (L.quotientFieldBorelFlag_scalar_stabilizer D m hm K T p)

/-- The whole flag ideal vanishes on the Borel, before reduction. -/
theorem quotientFieldBorelFlagIdeal_le_kernel :
    L.quotientFieldBorelFlagIdeal D m hm K ≤ RingHom.ker
      (NaiveOrthogonal.globalPullback (L.quotientFieldBorel D m hm K).inclusion).toRingHom := by
  let B := (L.quotientFieldBorel D m hm K).object
  let j := (L.quotientFieldBorel D m hm K).inclusion
  have hpoint := (L.quotientFieldBorelFlagIdeal_scalar_iff D m hm K
    (NaiveOrthogonal.globalRing B) (SchemeLinear.universalPoint B ≫ j)).mpr
      ⟨SchemeLinear.universalPoint B,rfl,by
        intro q hq
        apply Over.OverMorphism.ext
        exact (cancel_mono j.left).mp (congrArg (fun f => f.left) hq)⟩
  dsimp [B,j] at hpoint
  rw [SchemeLinear.universalPoint,Category.assoc,
    ← AffineFieldFlat.coordinate_expression,AffineEtaleReduction.coordinates_affineMap] at hpoint
  exact hpoint

/-- A regular map from same Borel into entire closed flag stabilizer. -/
def quotientFieldBorelFlagToClosed :
    (L.quotientFieldBorel D m hm K).object ⟶
      L.quotientFieldBorelFlagClosedObject D m hm K :=
  Classical.choose ((SchemeLinear.flagClosed_lift_iff _ _ _ _ _
    (L.quotientFieldBorel D m hm K).inclusion).mpr
      (L.quotientFieldBorelFlagIdeal_le_kernel D m hm K))

theorem quotientFieldBorelFlagToClosed_triangle :
    L.quotientFieldBorelFlagToClosed D m hm K ≫
      L.quotientFieldBorelFlagClosedInclusion D m hm K =
      (L.quotientFieldBorel D m hm K).inclusion :=
  Classical.choose_spec ((SchemeLinear.flagClosed_lift_iff _ _ _ _ _
    (L.quotientFieldBorel D m hm K).inclusion).mpr
      (L.quotientFieldBorelFlagIdeal_le_kernel D m hm K))

/-- The whole universal closed-stabilizer point has a UNIQUE Borel lift. -/
theorem quotientFieldBorelFlagClosed_lift :
    ∃! h : L.quotientFieldBorelFlagClosedObject D m hm K ⟶
        (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion =
        L.quotientFieldBorelFlagClosedInclusion D m hm K := by
  apply (L.quotientFieldBorelFlagIdeal_scalar_iff D m hm K _ _).mp
  change L.quotientFieldBorelFlagIdeal D m hm K ≤ RingHom.ker
    (AffineEtaleReduction.coordinates _
      ((AffineEtaleReduction.affineMap (Ideal.Quotient.mkₐ K
          (L.quotientFieldBorelFlagIdeal D m hm K)) ≫ (ComponentAffine.globalIso _).inv) ≫
        (ComponentAffine.globalIso _).hom)).toRingHom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,
    AffineEtaleReduction.coordinates_affineMap]
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- Its inverse is a regular map on the entire closed scheme. -/
def quotientFieldBorelFlagFromClosed :
    L.quotientFieldBorelFlagClosedObject D m hm K ⟶
      (L.quotientFieldBorel D m hm K).object :=
  Classical.choose (L.quotientFieldBorelFlagClosed_lift D m hm K)

theorem quotientFieldBorelFlagFromClosed_triangle :
    L.quotientFieldBorelFlagFromClosed D m hm K ≫
      (L.quotientFieldBorel D m hm K).inclusion =
      L.quotientFieldBorelFlagClosedInclusion D m hm K :=
  (Classical.choose_spec (L.quotientFieldBorelFlagClosed_lift D m hm K)).1

/-- Same Borel IS the entire flag stabilizer, with both
regular inverse fields and both whole inclusion triangles. -/
def quotientFieldBorelFlagStabilizerIso :
    (L.quotientFieldBorel D m hm K).object ≅
      L.quotientFieldBorelFlagClosedObject D m hm K where
  hom := L.quotientFieldBorelFlagToClosed D m hm K
  inv := L.quotientFieldBorelFlagFromClosed D m hm K
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
    have he : (L.quotientFieldBorelFlagToClosed D m hm K ≫
        L.quotientFieldBorelFlagFromClosed D m hm K) ≫
        (L.quotientFieldBorel D m hm K).inclusion =
        𝟙 _ ≫ (L.quotientFieldBorel D m hm K).inclusion := by
      rw [Category.assoc,L.quotientFieldBorelFlagFromClosed_triangle D m hm K,
        L.quotientFieldBorelFlagToClosed_triangle D m hm K,Category.id_comp]
    exact congrArg (fun f => f.left) he
  inv_hom_id := by
    letI : IsClosedImmersion (L.quotientFieldBorelFlagClosedInclusion D m hm K).left :=
      L.quotientFieldBorelFlagClosedInclusion_closed D m hm K
    apply Over.OverMorphism.ext
    apply (cancel_mono (L.quotientFieldBorelFlagClosedInclusion D m hm K).left).mp
    have he : (L.quotientFieldBorelFlagFromClosed D m hm K ≫
        L.quotientFieldBorelFlagToClosed D m hm K) ≫
        L.quotientFieldBorelFlagClosedInclusion D m hm K =
        𝟙 _ ≫ L.quotientFieldBorelFlagClosedInclusion D m hm K := by
      rw [Category.assoc,L.quotientFieldBorelFlagToClosed_triangle D m hm K,
        L.quotientFieldBorelFlagFromClosed_triangle D m hm K,Category.id_comp]
    exact congrArg (fun f => f.left) he

/-- Every whole scheme test is a Borel lift iff the entire flag ideal vanishes. No affine/reduced/field/nonempty receiver hypothesis. -/
theorem quotientFieldBorelFlag_stabilizer_allScheme
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    L.quotientFieldBorelFlagIdeal D m hm K ≤ RingHom.ker
      (NaiveOrthogonal.globalPullback p).toRingHom ↔
    ∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = p := by
  constructor
  · intro hp
    obtain ⟨q,hq⟩ := (SchemeLinear.flagClosed_lift_iff _ _ _ _ X p).mpr hp
    change q ≫ L.quotientFieldBorelFlagClosedInclusion D m hm K = p at hq
    refine ⟨q ≫ L.quotientFieldBorelFlagFromClosed D m hm K,?_,?_⟩
    · change (q ≫ L.quotientFieldBorelFlagFromClosed D m hm K) ≫
        (L.quotientFieldBorel D m hm K).inclusion = p
      rw [Category.assoc,L.quotientFieldBorelFlagFromClosed_triangle D m hm K]
      exact hq
    · intro h hh
      apply Over.OverMorphism.ext
      apply (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
      have he : h ≫ (L.quotientFieldBorel D m hm K).inclusion =
          (q ≫ L.quotientFieldBorelFlagFromClosed D m hm K) ≫
            (L.quotientFieldBorel D m hm K).inclusion := by
        rw [hh,Category.assoc,L.quotientFieldBorelFlagFromClosed_triangle D m hm K,hq]
      exact congrArg (fun f => f.left) he
  · rintro ⟨h,hh,_⟩
    apply (SchemeLinear.flagClosed_lift_iff _ _ _ _ X p).mp
    refine ⟨h ≫ L.quotientFieldBorelFlagToClosed D m hm K,?_⟩
    change (h ≫ L.quotientFieldBorelFlagToClosed D m hm K) ≫
      L.quotientFieldBorelFlagClosedInclusion D m hm K = p
    rw [Category.assoc,L.quotientFieldBorelFlagToClosed_triangle D m hm K,hh]

/-- The same isomorphism of underlying Schemes. -/
def quotientFieldBorelFlagStabilizerSchemeIso :
    (L.quotientFieldBorel D m hm K).object.left ≅
      (L.quotientFieldBorelFlagClosedObject D m hm K).left :=
  (Over.forget _).mapIso (L.quotientFieldBorelFlagStabilizerIso D m hm K)

theorem quotientFieldBorelFlagStabilizerSchemeIso_hom_triangle :
    (L.quotientFieldBorelFlagStabilizerSchemeIso D m hm K).hom ≫
      (L.quotientFieldBorelFlagClosedInclusion D m hm K).left =
        (L.quotientFieldBorel D m hm K).inclusion.left :=
  congrArg (fun f => f.left) (L.quotientFieldBorelFlagToClosed_triangle D m hm K)

theorem quotientFieldBorelFlagStabilizerSchemeIso_inv_triangle :
    (L.quotientFieldBorelFlagStabilizerSchemeIso D m hm K).inv ≫
      (L.quotientFieldBorel D m hm K).inclusion.left =
        (L.quotientFieldBorelFlagClosedInclusion D m hm K).left :=
  congrArg (fun f => f.left) (L.quotientFieldBorelFlagFromClosed_triangle D m hm K)

/-- The flag equations cut out EXACTLY the whole Borel ideal,
including every nilpotent equation. This is not a radical equality. -/
theorem quotientFieldBorelFlagIdeal_eq_kernel :
    L.quotientFieldBorelFlagIdeal D m hm K = RingHom.ker
      (NaiveOrthogonal.globalPullback (L.quotientFieldBorel D m hm K).inclusion).toRingHom := by
  apply le_antisymm (L.quotientFieldBorelFlagIdeal_le_kernel D m hm K)
  intro x hx
  let j := (L.quotientFieldBorel D m hm K).inclusion
  let q := L.quotientFieldBorelFlagFromClosed D m hm K
  let π := Ideal.Quotient.mkₐ K (L.quotientFieldBorelFlagIdeal D m hm K)
  let ψ := AffineEtaleReduction.coordinates _
    (q ≫ (ComponentAffine.globalIso (L.quotientFieldBorel D m hm K).object).hom)
  have hc : AffineEtaleReduction.coordinates _
      ((q ≫ j) ≫ (ComponentAffine.globalIso _).hom) = π := by
    rw [show q ≫ j = L.quotientFieldBorelFlagClosedInclusion D m hm K from
      L.quotientFieldBorelFlagFromClosed_triangle D m hm K]
    change AffineEtaleReduction.coordinates _
      ((AffineEtaleReduction.affineMap π ≫ (ComponentAffine.globalIso _).inv) ≫
        (ComponentAffine.globalIso _).hom) = π
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,
      AffineEtaleReduction.coordinates_affineMap]
  have hf : AffineEtaleReduction.coordinates _
      ((q ≫ j) ≫ (ComponentAffine.globalIso _).hom) =
      ψ.comp (NaiveOrthogonal.globalPullback j) := by
    rw [Category.assoc,← AffineFieldFlat.coordinate_square j,← Category.assoc]
    rw [← AffineEtaleReduction.affineMap_coordinates _
      (q ≫ (ComponentAffine.globalIso (L.quotientFieldBorel D m hm K).object).hom),
      ← AffineEtaleReduction.affineMap_comp,AffineEtaleReduction.coordinates_affineMap]
  have hfactor : π = ψ.comp (NaiveOrthogonal.globalPullback j) := hc.symm.trans hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = 0
  rw [hfactor]
  change ψ (NaiveOrthogonal.globalPullback j x) = 0
  change NaiveOrthogonal.globalPullback j x = 0 at hx
  rw [hx,map_zero]

/-- The Borel stabilizes the entire scalar-extended flag iff a
UNIQUE regular lift exists, over every commutative algebra. -/
theorem quotientFieldBorelFlag_subspace_stabilizer
    (T : Type u) [CommRing T] [Algebra K T]
    (p : AffineEtaleReduction.affine (A := K) T ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) :
    (∀ W ∈ L.quotientFieldBorelChevalleyFlag D m hm K,
      ∀ (d : Bool) (z : T ⊗[K] (L.quotientFieldBorelLineIndex D m hm K → K)),
        z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor T T W.subtype) →
        SchemeLinear.operators _ (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelLineRepresentation D m hm K) T
          (SchemeLinear.directionPoint _ p d) z ∈
          LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor T T W.subtype)) ↔
    ∃! h : AffineEtaleReduction.affine (A := K) T ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion = p :=
  (SchemeLinear.flagIdeal_le_ker_iff_subspaces _ _ _ _ T p).symm.trans
    (L.quotientFieldBorelFlagIdeal_scalar_iff D m hm K T p)

/-- The same isomorphism OVER the ambient group scheme E. -/
def quotientFieldBorelFlagStabilizerOverIso :
    Over.mk (L.quotientFieldBorel D m hm K).inclusion.left ≅
      Over.mk (L.quotientFieldBorelFlagClosedInclusion D m hm K).left :=
  Over.isoMk (L.quotientFieldBorelFlagStabilizerSchemeIso D m hm K)
    (L.quotientFieldBorelFlagStabilizerSchemeIso_hom_triangle D m hm K)
end LocalDensityMass.BasedLattice
