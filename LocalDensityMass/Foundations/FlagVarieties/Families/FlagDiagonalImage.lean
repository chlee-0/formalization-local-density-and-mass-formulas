import LocalDensityMass.Foundations.FlagVarieties.Families.FlagCommutativeContainment
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelFlagJointKernel

/-! The diagonal character coordinate image. The range algebra and
whole unit fibre precede any image group, smoothness or split-section claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.UnitCharacterImage
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance scalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k)))
  {N : ℕ} (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))

/-- Both diagonal coordinates, including their inverse values. -/
def value (i : Fin N × Bool) : NaiveOrthogonal.globalRing G :=
  if i.2 then ((RepresentationProjectiveCharts.scalarUnitEquiv G (χ i.1))⁻¹).val
  else (RepresentationProjectiveCharts.scalarUnitEquiv G (χ i.1)).val

def evaluation : MvPolynomial (Fin N × Bool) k →ₐ[k] NaiveOrthogonal.globalRing G :=
  MvPolynomial.aeval (value G χ)

/-- The literal coordinate range; no radical or reduced replacement. -/
abbrev algebra : Subalgebra k (NaiveOrthogonal.globalRing G) := (evaluation G χ).range

def projection : G ⟶ AffineEtaleReduction.affine (A := k) (algebra G χ) :=
  (NaiveOrthogonal.affineOverHomEquiv (algebra G χ) G).symm (algebra G χ).val

def inclusion : AffineEtaleReduction.affine (A := k) (algebra G χ) ⟶
    AffineEtaleReduction.affine (A := k) (MvPolynomial (Fin N × Bool) k) :=
  AffineEtaleReduction.affineMap (evaluation G χ).rangeRestrict

/-- The coordinate image is finite type, also for N=0. -/
theorem finiteType : Algebra.FiniteType k (algebra G χ) :=
  Algebra.FiniteType.of_surjective (evaluation G χ).rangeRestrict
    (evaluation G χ).rangeRestrict_surjective

/-- The image inclusion is a whole closed immersion. -/
theorem inclusion_closed : IsClosedImmersion (inclusion G χ).left :=
  IsClosedImmersion.spec_of_surjective _ (evaluation G χ).rangeRestrict_surjective

/-- Its entire defining ideal is exactly the evaluation kernel. -/
theorem coordinate_kernel : RingHom.ker (evaluation G χ).rangeRestrict.toRingHom =
    RingHom.ker (evaluation G χ).toRingHom := AlgHom.ker_rangeRestrict _

/-- The literal image coordinates retain the multiplicative inverse equation. -/
theorem inverse_relation (i : Fin N) :
    (evaluation G χ).rangeRestrict (MvPolynomial.X (i,false)) *
      (evaluation G χ).rangeRestrict (MvPolynomial.X (i,true)) = 1 := by
  apply Subtype.val_injective
  change evaluation G χ (MvPolynomial.X (i,false)) *
    evaluation G χ (MvPolynomial.X (i,true)) = 1
  simp only [evaluation,MvPolynomial.aeval_X,value,Bool.false_eq_true,↓reduceIte]
  exact (RepresentationProjectiveCharts.scalarUnitEquiv G (χ i)).val_inv

/-- Factorization of the same character-coordinate map. -/
theorem triangle : projection G χ ≫ inclusion G χ =
    (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin N × Bool) k) G).symm (evaluation G χ) := by
  apply (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin N × Bool) k) G).injective
  rw [inclusion,ComponentAffine.coordinates_spec_comp]
  simp only [projection,Equiv.apply_symm_apply]
  rfl

/-- All Scheme fibres of the image projection are precisely character fibres. -/
theorem fibre_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G) :
    p ≫ projection G χ = q ≫ projection G χ ↔ ∀ i, p ≫ χ i = q ≫ χ i := by
  let : IsClosedImmersion (inclusion G χ).left := inclusion_closed G χ
  let : Mono (inclusion G χ) := Over.mono_of_mono_left _
  rw [← cancel_mono (inclusion G χ)]
  simp only [Category.assoc,triangle]
  rw [← (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin N × Bool) k) X).injective.eq_iff]
  simp only [NaiveOrthogonal.affineOverHomEquiv_comp,Equiv.apply_symm_apply]
  constructor
  · intro h i
    apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
    apply Units.ext
    have he := AlgHom.congr_fun h (MvPolynomial.X (i,false))
    simpa [evaluation,value,RepresentationProjectiveCharts.scalarUnitEquiv_precompose] using he
  · intro h
    apply MvPolynomial.algHom_ext
    rintro ⟨i,d⟩
    have he := congrArg (RepresentationProjectiveCharts.scalarUnitEquiv X) (h i)
    rw [RepresentationProjectiveCharts.scalarUnitEquiv_precompose,
      RepresentationProjectiveCharts.scalarUnitEquiv_precompose] at he
    cases d
    · simpa [evaluation,value] using congrArg Units.val he
    · simpa [evaluation,value] using congrArg (fun a => (a⁻¹).val) he

variable [GrpObj G] [∀ i, IsMonHom (χ i)]

/-- The whole unit fibre uses the same group unit on every Scheme. -/
theorem unit_fibre_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ projection G χ = (1 : X ⟶ G) ≫ projection G χ ↔ ∀ i, p ≫ χ i = 1 := by
  rw [fibre_iff]
  simp only [MonObj.one_comp]
end LocalDensityMass.UnitCharacterImage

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
local instance ownScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance ownFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance ownToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc

/-- The OLD characters, pulled to same chosen Borel through its Iso. -/
def quotientFieldBorelDiagonalCharacter
    (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
      L.quotientFieldBorelChevalleyFlag D m hm K)
    (i : Fin N) : (B0).object ⟶ Unitriangular.glObject K 1 := by
  exact L.quotientFieldBorelFlagToClosed D m hm K ≫
    L.quotientFieldFlagDiagonalCharacter D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) c hc i

theorem quotientFieldBorelDiagonalCharacter_group (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) := by
  let : IsMonHom (L.quotientFieldFlagDiagonalCharacter D m hm K s0 c hc i) :=
    L.quotientFieldFlagDiagonalCharacter_group D m hm K s0 c hc i
  change IsMonHom (_ ≫ _)
  infer_instance

local instance ownCharacterGroup (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i

/-- Same representation and both diagonal arrays on every Scheme. -/
theorem quotientFieldBorelDiagonalCharacter_arrays
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object) (i : Fin N) :
    let a := RepresentationProjectiveCharts.scalarUnitEquiv X
      (p ≫ L.quotientFieldBorelDiagonalCharacter D m hm K c hc i)
    a.val = (L.quotientFieldBorelTriangularArrays D m hm K c X (p ≫ (B0).inclusion)).matrix i i ∧
      (a⁻¹).val = (L.quotientFieldBorelTriangularArrays D m hm K c X (p ≫ (B0).inclusion)).inverse i i := by
  have ht : L.quotientFieldBorelFlagToClosed D m hm K ≫
      L.quotientFieldFlagClosedInclusion D m hm K s0 = (B0).inclusion :=
    L.quotientFieldBorelFlagToClosed_triangle D m hm K
  have h := L.quotientFieldFlagDiagonalCharacter_arrays D m hm K s0 c hc i X
    (p ≫ L.quotientFieldBorelFlagToClosed D m hm K)
  simpa only [quotientFieldBorelDiagonalCharacter,Category.assoc,
    ht] using h

/-- The chosen-Borel diagonal coordinate range. -/
def quotientFieldBorelDiagonalImageAlgebra
    (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
      L.quotientFieldBorelChevalleyFlag D m hm K) : Subalgebra K (NaiveOrthogonal.globalRing (B0).object) := by
  exact UnitCharacterImage.algebra (B0).object (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

def quotientFieldBorelDiagonalImageProjection
    (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
      L.quotientFieldBorelChevalleyFlag D m hm K) : (B0).object ⟶
    AffineEtaleReduction.affine (A := K) (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
  UnitCharacterImage.projection (B0).object (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- Projection, closed image inclusion, exact ideal and finite type. -/
theorem quotientFieldBorelDiagonalImage_geometry :
    Algebra.FiniteType K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) ∧
    IsClosedImmersion (UnitCharacterImage.inclusion (B0).object
      (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)).left ∧
    RingHom.ker (UnitCharacterImage.evaluation (B0).object
      (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)).rangeRestrict.toRingHom =
    RingHom.ker (UnitCharacterImage.evaluation (B0).object
      (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)).toRingHom ∧
    L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ≫
      UnitCharacterImage.inclusion (B0).object (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) =
      (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (Fin N × Bool) K) (B0).object).symm
        (UnitCharacterImage.evaluation (B0).object (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)) :=
  ⟨UnitCharacterImage.finiteType _ _,UnitCharacterImage.inclusion_closed _ _,
    UnitCharacterImage.coordinate_kernel _ _,UnitCharacterImage.triangle _ _⟩

/-- Exact old whole joint kernel detects the image unit fibre, for every Scheme. -/
theorem quotientFieldBorelDiagonalImage_jointKernel
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object) :
    p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc =
      (1 : X ⟶ (B0).object) ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ↔
    ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
      q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
        p ≫ L.quotientFieldBorelFlagToClosed D m hm K := by
  have ht : L.quotientFieldBorelFlagToClosed D m hm K ≫
      L.quotientFieldFlagClosedInclusion D m hm K s0 = (B0).inclusion :=
    L.quotientFieldBorelFlagToClosed_triangle D m hm K
  change (p ≫ UnitCharacterImage.projection (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) =
    (1 : X ⟶ (B0).object) ≫ UnitCharacterImage.projection (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)) ↔ _
  rw [UnitCharacterImage.unit_fibre_iff]
  rw [L.quotientFieldFlagJointKernel_lift_iff D m hm K s0 c hc X
    (p ≫ L.quotientFieldBorelFlagToClosed D m hm K)]
  constructor
  · intro hp i
    have h := (L.quotientFieldBorelDiagonalCharacter_arrays D m hm K c hc X p i).1
    rw [hp i,map_one] at h
    simpa only [Category.assoc,ht,Units.val_one] using h.symm
  · intro hp i
    apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
    apply Units.ext
    rw [map_one]
    exact (L.quotientFieldBorelDiagonalCharacter_arrays D m hm K c hc X p i).1.trans
      (by simpa only [Category.assoc,ht,Units.val_one] using hp i)

omit c hc in
/-- Same chosen Borel supplies its basis and all image unit fibres internally. -/
theorem quotientFieldBorelDiagonalImage_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    Algebra.FiniteType K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) ∧
    ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object),
      (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc =
        (1 : X ⟶ (B0).object) ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ↔
      ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
        q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
          p ≫ L.quotientFieldBorelFlagToClosed D m hm K) := by
  obtain ⟨N,c,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  have hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0 := by
    intro j
    exact he ⟨j.val+1,Nat.lt_succ_of_le (Nat.succ_le_of_lt j.isLt)⟩
  exact ⟨N,c,hc,(L.quotientFieldBorelDiagonalImage_geometry D m hm K c hc).1,
    L.quotientFieldBorelDiagonalImage_jointKernel D m hm K c hc⟩
end LocalDensityMass.BasedLattice
