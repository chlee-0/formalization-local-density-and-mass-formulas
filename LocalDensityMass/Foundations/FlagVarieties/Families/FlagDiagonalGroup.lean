import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalImage
import LocalDensityMass.Geometry.Smoothening.AffineHopfSubalgebraBasic
import LocalDensityMass.Geometry.Smoothening.AffineHopfRepresentation

/-! Group structure on the same diagonal image algebra.
Whole coordinate operations precede any flatness or torus claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))

/-- The same diagonal and inverse values retain whole pullback. -/
theorem value_pullback {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G) (a : Fin N × Bool) :
    NaiveOrthogonal.globalPullback p (value G χ a) = value X (fun i => p ≫ χ i) a := by
  rcases a with ⟨i,d⟩
  cases d <;> simp [value,RepresentationProjectiveCharts.scalarUnitEquiv_precompose]

variable [GrpObj G] [∀ i, IsMonHom (χ i)]

/-- Character multiplication controls both coordinate families on all Schemes. -/
theorem value_mul (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G) (a : Fin N × Bool) :
    value X (fun i => (p*q) ≫ χ i) a =
      value X (fun i => p ≫ χ i) a * value X (fun i => q ≫ χ i) a := by
  rcases a with ⟨i,d⟩
  cases d
  · simp only [value,Bool.false_eq_true,↓reduceIte,MonObj.mul_comp,map_mul,Units.val_mul]
  · simp only [value,↓reduceIte,MonObj.mul_comp,map_mul,mul_inv_rev,Units.val_mul]
    exact mul_comm _ _

theorem value_inv (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) (i : Fin N) (d : Bool) :
    value X (fun j => p⁻¹ ≫ χ j) (i,d) = value X (fun j => p ≫ χ j) (i,!d) := by
  cases d <;> simp [value,GrpObj.inv_comp,map_inv]

theorem value_one (X : Over (NaiveOrthogonal.Base (A := k))) (a : Fin N × Bool) :
    value X (fun i => (1 : X ⟶ G) ≫ χ i) a = 1 := by
  rcases a with ⟨i,d⟩
  cases d <;> simp [value,MonObj.one_comp]

variable [IsAffine G.left]
local notation "R" => NaiveOrthogonal.globalRing G
local instance ownCoordinateGroup : GrpObj (affine (A := k) R) := AffineFieldFlat.coordinateGroup G
local instance ownGlobalHomGroup : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
local instance ownGlobalInvGroup : IsMonHom (ComponentAffine.globalIso G).inv := CategoryTheory.instIsMonHomInvOfHom _

omit [GrpObj G] [∀ i, IsMonHom (χ i)] in
/-- Affine coordinates evaluate the same global unit values. -/
theorem value_on_coordinates (T : Type u) [CommRing T] [Algebra k T]
    (θ : NaiveOrthogonal.globalRing G →ₐ[k] T) (a : Fin N × Bool) :
    value (affine (A := k) T)
      (fun i => (affineMap θ ≫ (ComponentAffine.globalIso G).inv) ≫ χ i) a =
    (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)) (θ (value G χ a)) := by
  let p := affineMap θ ≫ (ComponentAffine.globalIso G).inv
  have hc : NaiveOrthogonal.globalPullback p =
      (NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)).comp θ := by
    have h : NaiveOrthogonal.affineOverHomEquiv R (affine (A := k) T)
        (p ≫ (ComponentAffine.globalIso G).hom) = NaiveOrthogonal.globalPullback p := by
      rw [NaiveOrthogonal.affineOverHomEquiv_comp,AffineRegularFunctionDescent.globalIso_coordinates,AlgHom.comp_id]
    have hp : p ≫ (ComponentAffine.globalIso G).hom = affineMap θ := by
      dsimp only [p]
      rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [hp,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap] at h
    exact h.symm
  exact (value_pullback G χ p a).symm.trans (AlgHom.congr_fun hc (value G χ a))

/-- Group characters supply the whole group-like tensor equation internally. -/
theorem value_comul (a : Fin N × Bool) :
    comultiplication (A := k) R (value G χ a) = value G χ a ⊗ₜ[k] value G χ a := by
  let T := R ⊗[k] R
  let l : R →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hpq : (affineMap l ≫ (ComponentAffine.globalIso G).inv) *
      (affineMap r ≫ (ComponentAffine.globalIso G).inv) =
      affineMap (comultiplication (A := k) R) ≫ (ComponentAffine.globalIso G).inv := by
    rw [← MonObj.mul_comp]
    congr 1
    exact (affineMap_coordinates R _).symm
  have h := value_mul G χ (affine (A := k) T)
    (affineMap l ≫ (ComponentAffine.globalIso G).inv)
    (affineMap r ≫ (ComponentAffine.globalIso G).inv) a
  rw [hpq,value_on_coordinates,value_on_coordinates,value_on_coordinates] at h
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) T
  exact h.trans (by
    rw [← map_mul]
    congr 1
    change (value G χ a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] value G χ a) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul])

theorem value_coinverse (i : Fin N) (d : Bool) :
    coinverse (A := k) R (value G χ (i,d)) = value G χ (i,!d) := by
  have hid : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
    rw [← AffineGroupCoalgebra.coordinates_id (k := k) R,affineMap_coordinates]
  have hi : (affineMap (AlgHom.id k R) ≫ (ComponentAffine.globalIso G).inv)⁻¹ =
      affineMap (coinverse (A := k) R) ≫ (ComponentAffine.globalIso G).inv := by
    rw [hid,← GrpObj.inv_comp]
    exact congrArg (fun f => f ≫ (ComponentAffine.globalIso G).inv) (affineMap_coordinates R _).symm
  have h := value_inv G χ (affine (A := k) R)
    (affineMap (AlgHom.id k R) ≫ (ComponentAffine.globalIso G).inv) i d
  rw [hi,value_on_coordinates,value_on_coordinates] at h
  exact AffinePrimitiveAdditiveMap.coeff_injective (k := k) R h

theorem value_counit (a : Fin N × Bool) : counit (A := k) R (value G χ a) = 1 := by
  have hu : affineMap (counit (A := k) R) ≫ (ComponentAffine.globalIso G).inv =
      (1 : affine (A := k) k ⟶ G) := by
    change affineMap (coordinates R (1 : affine (A := k) k ⟶ affine (A := k) R)) ≫ _ = _
    rw [affineMap_coordinates,MonObj.one_comp]
  have h := value_on_coordinates G χ k (counit (A := k) R) a
  rw [hu,value_one] at h
  apply AffinePrimitiveAdditiveMap.coeff_injective (k := k) k
  exact h.symm.trans (map_one _).symm


/-- The value is an element of the same old range algebra. -/
def generator (a : Fin N × Bool) : algebra G χ :=
  ⟨value G χ a, ⟨MvPolynomial.X a,by simp [evaluation]⟩⟩

/-- The entire old range is closed under the source inverse. -/
theorem inverse_mem {x : R} (hx : x ∈ algebra G χ) : coinverse (A := k) R x ∈ algebra G χ := by
  have hle : algebra G χ ≤ (algebra G χ).comap (coinverse (A := k) R) := by
    change (MvPolynomial.aeval (value G χ)).range ≤ _
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply Algebra.adjoin_le
    rintro x ⟨⟨i,d⟩,rfl⟩
    change coinverse (A := k) R (value G χ (i,d)) ∈ algebra G χ
    rw [value_coinverse]
    exact (generator G χ (i,!d)).property
  exact hle hx

def inverse : algebra G χ →ₐ[k] algebra G χ :=
  ((coinverse (A := k) R).comp (algebra G χ).val).codRestrict _ (fun x => inverse_mem G χ x.property)

theorem inverse_coordinates : (algebra G χ).val.comp (inverse G χ) =
    (coinverse (A := k) R).comp (algebra G χ).val := rfl

/-- The entire coproduct lies in the tensor-square inclusion image. -/
theorem delta_mem {x : R} (hx : x ∈ algebra G χ) :
    comultiplication (A := k) R x ∈
      (Algebra.TensorProduct.map (algebra G χ).val (algebra G χ).val).range := by
  let B := algebra G χ
  let j := Algebra.TensorProduct.map B.val B.val
  have hle : B ≤ j.range.comap (comultiplication (A := k) R) := by
    change (MvPolynomial.aeval (value G χ)).range ≤ _
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply Algebra.adjoin_le
    rintro x ⟨a,rfl⟩
    refine ⟨generator G χ a ⊗ₜ[k] generator G χ a,?_⟩
    change j _ = comultiplication (A := k) R (value G χ a)
    rw [value_comul]
    rfl
  exact hle hx

def deltaValue (x : algebra G χ) : algebra G χ ⊗[k] algebra G χ := Classical.choose (delta_mem G χ x.property)

theorem deltaValue_spec (x : algebra G χ) :
    Algebra.TensorProduct.map (algebra G χ).val (algebra G χ).val (deltaValue G χ x) =
      comultiplication (A := k) R x.val := Classical.choose_spec (delta_mem G χ x.property)

/-- The source coproduct restricts to the same old range, with all algebra laws. -/
def delta : algebra G χ →ₐ[k] algebra G χ ⊗[k] algebra G χ where
  toFun := deltaValue G χ
  map_zero' := by
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    rw [deltaValue_spec,map_zero];exact map_zero _
  map_one' := by
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    rw [deltaValue_spec,map_one];exact map_one _
  map_add' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    rw [map_add,deltaValue_spec,deltaValue_spec,deltaValue_spec];exact map_add _ _ _
  map_mul' x y := by
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    rw [map_mul,deltaValue_spec,deltaValue_spec,deltaValue_spec];exact map_mul _ _ _
  commutes' a := by
    apply TensorSubalgebraIntersection.square_injective (algebra G χ)
    rw [deltaValue_spec]
    exact (congrArg (comultiplication (A := k) R) ((algebra G χ).val.commutes a)).trans
      ((comultiplication (A := k) R).commutes a) |>.trans
        ((Algebra.TensorProduct.map (algebra G χ).val (algebra G χ).val).commutes a).symm

theorem delta_coordinates :
    (Algebra.TensorProduct.map (algebra G χ).val (algebra G χ).val).comp (delta G χ) =
      (comultiplication (A := k) R).comp (algebra G χ).val := AlgHom.ext (deltaValue_spec G χ)

def epsilon : algebra G χ →ₐ[k] k := (counit (A := k) R).comp (algebra G χ).val

/-- OLD Hopf-subalgebra reflection constructs the image group internally. -/
@[instance_reducible] def group : GrpObj (affine (A := k) (algebra G χ)) :=
  AffineHopfRepresentation.group _ (delta G χ) (epsilon G χ) (inverse G χ)
    (AffineHopfSubalgebra.counit_left _ _ _ (delta_coordinates G χ) rfl)
    (AffineHopfSubalgebra.counit_right _ _ _ (delta_coordinates G χ) rfl)
    (AffineHopfSubalgebra.antipode_left _ _ _ _ (delta_coordinates G χ) rfl (inverse_coordinates G χ))
    (AffineHopfSubalgebra.coassociativity _ _ (delta_coordinates G χ))

/-- All three group operations retain the restricted coordinate maps. -/
theorem group_operations :
    letI := group G χ
    (η[affine (A := k) (algebra G χ)]).left = Spec.map (CommRingCat.ofHom (epsilon G χ).toRingHom) ∧
    ComponentAffine.tensorComparison (algebra G χ) ≫ μ[affine (A := k) (algebra G χ)] = affineMap (delta G χ) ∧
    ι[affine (A := k) (algebra G χ)] = affineMap (inverse G χ) := by
  exact ⟨AffineHopfRepresentation.group_unit _ _ _ _ _ _ _ _,
    AffineHopfRepresentation.group_multiplication_tensor _ _ _ _ _ _ _ _,
    AffineHopfRepresentation.group_inverse _ _ _ _ _ _ _ _⟩

/-- The same old projection is a regular group map. -/
theorem projection_group :
    letI := group G χ
    IsMonHom (projection G χ) := by
  let := group G χ
  have hp : projection G χ = (ComponentAffine.globalIso G).hom ≫ affineMap (algebra G χ).val := by
    apply (NaiveOrthogonal.affineOverHomEquiv (algebra G χ) G).injective
    rw [ComponentAffine.coordinates_spec_comp,AffineRegularFunctionDescent.globalIso_coordinates,AlgHom.id_comp]
    exact (NaiveOrthogonal.affineOverHomEquiv (algebra G χ) G).apply_symm_apply _
  let : IsMonHom (affineMap (algebra G χ).val) :=
    ComponentAffine.isMonHom_from_coordinates _ (epsilon G χ) (delta G χ)
      (group_operations G χ).1 (group_operations G χ).2.1 rfl (delta_coordinates G χ).symm
  rw [hp]
  infer_instance

local instance ownImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance ownProjectionGroup : IsMonHom (projection G χ) := projection_group G χ

/-- The OLD fibre criterion now uses the image group unit. -/
theorem kernel_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ projection G χ = 1 ↔ ∀ i, p ≫ χ i = 1 := by
  rw [← unit_fibre_iff G χ X p,MonObj.one_comp]

/-- Every Scheme has exactly the whole-kernel lifts detected by the old characters. -/
theorem kernel_lift_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃! q : X ⟶ GroupSchemeKernel.object (projection G χ),
      q ≫ GroupSchemeKernel.inclusion (projection G χ) = p) ↔ ∀ i, p ≫ χ i = 1 := by
  constructor
  · rintro ⟨q,hq,_⟩
    apply (kernel_iff G χ X p).mp
    rw [← hq,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  · intro hp
    have he := (kernel_iff G χ X p).mpr hp
    exact ⟨GroupSchemeKernel.lift _ p he,GroupSchemeKernel.lift_inclusion _ p he,
      fun q hq => GroupSchemeKernel.lift_unique _ p he q hq⟩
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
local instance diagonalGroupOwnScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance diagonalGroupOwnFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance diagonalGroupOwnToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc


local instance diagonalGroupCharacter (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i

/-- Group on the same already constructed coordinate image. -/
@[instance_reducible] def quotientFieldBorelDiagonalImageGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  UnitCharacterImage.group (B0).object (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

local instance dilatationImageGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  L.quotientFieldBorelDiagonalImageGroup D m hm K c hc

/-- The projection is now a whole regular group map. -/
theorem quotientFieldBorelDiagonalImageProjection_group :
    IsMonHom (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) := by
  exact UnitCharacterImage.projection_group (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

local instance dilatationProjectionGroup :
    IsMonHom (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) :=
  L.quotientFieldBorelDiagonalImageProjection_group D m hm K c hc

/-- Every Scheme test retains all three group equations. -/
theorem quotientFieldBorelDiagonalImageProjection_group_tests
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (1 : X ⟶ (B0).object) ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc = 1 ∧
    (∀ p q : X ⟶ (B0).object, (p*q) ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc =
      (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) *
      (q ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc)) ∧
    (∀ p : X ⟶ (B0).object, p⁻¹ ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc =
      (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc)⁻¹) :=
  ⟨MonObj.one_comp _,fun p q => MonObj.mul_comp p q _,fun p => GrpObj.inv_comp p _⟩

/-- The image-group kernel still has the unchanged OLD whole joint-kernel criterion. -/
theorem quotientFieldBorelDiagonalImage_kernel_iff
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object) :
    p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc = 1 ↔
    ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
      q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
        p ≫ L.quotientFieldBorelFlagToClosed D m hm K := by
  have h := L.quotientFieldBorelDiagonalImage_jointKernel D m hm K c hc X p
  rw [MonObj.one_comp] at h
  exact h

local instance ownKernelGroup : GrpObj (GroupSchemeKernel.object
    (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc)) := GroupSchemeKernel.groupObject _
local instance ownJointGroup : GrpObj (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object :=
  (L.quotientFieldFlagJointKernel D m hm K s0 c hc).group

/-- The whole image kernel and OLD joint kernel are ACTUALLY group-isomorphic,
with both inclusion triangles retained. -/
theorem quotientFieldBorelDiagonalImage_kernel_iso :
    ∃ e : GroupSchemeKernel.object (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ≅
        (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
        GroupSchemeKernel.inclusion (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ≫
          L.quotientFieldBorelFlagToClosed D m hm K ∧
      e.inv ≫ GroupSchemeKernel.inclusion (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) =
        (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion ≫
          L.quotientFieldBorelFlagFromClosed D m hm K := by
  let q := L.quotientFieldBorelDiagonalImageProjection D m hm K c hc
  let J := L.quotientFieldFlagJointKernel D m hm K s0 c hc
  let b := L.quotientFieldBorelFlagStabilizerIso D m hm K
  let : IsMonHom b.hom := L.quotientFieldBorelFlagToClosed_group D m hm K
  let : IsMonHom b.inv := L.quotientFieldBorelFlagFromClosed_group D m hm K
  let : IsMonHom J.inclusion := J.isMonHom
  let : IsClosedImmersion J.inclusion.left := J.closed
  let : Mono J.inclusion := Over.mono_of_mono_left J.inclusion
  let : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
  let : Mono (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_mono q
  obtain ⟨f,hf,_⟩ := (L.quotientFieldBorelDiagonalImage_kernel_iff D m hm K c hc _
    (GroupSchemeKernel.inclusion q)).mp (GroupSchemeKernel.inclusion_identity q)
  change f ≫ J.inclusion = GroupSchemeKernel.inclusion q ≫ b.hom at hf
  have hj : (J.inclusion ≫ b.inv) ≫ L.quotientFieldBorelFlagToClosed D m hm K = J.inclusion := by
    change (J.inclusion ≫ b.inv) ≫ b.hom = J.inclusion
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hunit : (J.inclusion ≫ b.inv) ≫ q = 1 := by
    apply (L.quotientFieldBorelDiagonalImage_kernel_iff D m hm K c hc _ _).mpr
    refine ⟨𝟙 _,?_,?_⟩
    · simpa only [Category.id_comp] using hj.symm
    · intro p hp
      apply (cancel_mono J.inclusion).mp
      rw [Category.id_comp,hp,hj]
  let g := GroupSchemeKernel.lift q (J.inclusion ≫ b.inv) hunit
  have hg : g ≫ GroupSchemeKernel.inclusion q = J.inclusion ≫ b.inv := GroupSchemeKernel.lift_inclusion _ _ _
  let : IsMonHom g := GroupSchemeKernel.lift_isMonHom _ _ _
  let : IsMonHom f := GroupSchemeKernel.factor_isMonHom J.inclusion
    (GroupSchemeKernel.inclusion q ≫ b.hom) f hf
  have hfg : f ≫ g = 𝟙 _ := by
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    rw [Category.assoc,hg,← Category.assoc,hf,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply (cancel_mono J.inclusion).mp
    rw [Category.assoc,hf,← Category.assoc,hg,Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.id_comp]
  exact ⟨⟨f,g,hfg,hgf⟩,inferInstance,inferInstance,hf,hg⟩

omit c hc in
/-- Same chosen Borel supplies its basis and image group projection internally. -/
theorem quotientFieldBorelDiagonalImageGroup_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    letI := L.quotientFieldBorelDiagonalImageGroup D m hm K c hc
    IsMonHom (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ∧
    ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object),
      (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc = 1 ↔
      ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
        q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
          p ≫ L.quotientFieldBorelFlagToClosed D m hm K) := by
  obtain ⟨N,c,hc,_,_⟩ := L.quotientFieldBorelDiagonalImage_exists D m hm K
  exact ⟨N,c,hc,L.quotientFieldBorelDiagonalImageProjection_group D m hm K c hc,
    L.quotientFieldBorelDiagonalImage_kernel_iff D m hm K c hc⟩
end LocalDensityMass.BasedLattice
