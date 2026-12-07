import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGeometry
import LocalDensityMass.Geometry.Smoothening.HopfSkewPrimitiveNormalization
import LocalDensityMass.Foundations.Representations.IntegralCharacterTorsion

/-! Explicit group algebra of the same image and its characters.
Every coordinate operation is retained before any split-torus or section claim. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance groupAlgebraScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))
  [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left]
local instance groupAlgebraImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance groupAlgebraImageBialgebra : Bialgebra k (algebra G χ) :=
  { AffineHopf.bialgebra (k := k) (algebra G χ) with toAlgebra := inferInstance }
local instance groupAlgebraImageHopf : HopfAlgebra k (algebra G χ) :=
  { AffineHopf.hopf (k := k) (algebra G χ) with toBialgebra := groupAlgebraImageBialgebra G χ }
local instance groupAlgebraImageCoalgebra : Coalgebra k (algebra G χ) :=
  (groupAlgebraImageBialgebra G χ).toCoalgebra
local notation "M" => GroupLike k (algebra G χ)
local notation "P" => MonoidAlgebra k M

/-- The coordinate evaluation of the group algebra of all characters. -/
def groupAlgebraMap : P →ₐ[k] algebra G χ :=
  MonoidAlgebra.lift k (algebra G χ) M (GroupLike.valMonoidHom k (algebra G χ))

/-- Group-algebra monomials retain their coordinates. -/
theorem groupAlgebraMap_single (a : M) (r : k) :
    groupAlgebraMap G χ (MonoidAlgebra.single a r) = r • a.val :=
  MonoidAlgebra.lift_single _ a r

/-- The proved basis gives bijectivity. No group-algebra certificate is supplied. -/
theorem groupAlgebraMap_bijective : Function.Bijective (groupAlgebraMap G χ) := by
  let e := (MonoidAlgebra.basis M k).equiv (groupLikeBasis G χ) (Equiv.refl M)
  have he : (groupAlgebraMap G χ).toLinearMap = e.toLinearMap := by
    apply (MonoidAlgebra.basis M k).ext
    intro a
    simp only [MonoidAlgebra.basis_apply,AlgHom.toLinearMap_apply,groupAlgebraMap_single,one_smul]
    exact ((Basis.equiv_apply (MonoidAlgebra.basis M k) a (groupLikeBasis G χ) (Equiv.refl M)).trans (groupLikeBasis_apply G χ a)).symm
  change Function.Bijective (groupAlgebraMap G χ).toLinearMap
  rw [he]
  exact e.bijective

/-- The entire same image algebra is explicitly the group algebra of its characters. -/
def groupAlgebraIso : P ≃ₐ[k] algebra G χ :=
  AlgEquiv.ofBijective (groupAlgebraMap G χ) (groupAlgebraMap_bijective G χ)

theorem groupAlgebraIso_single (a : M) :
    groupAlgebraIso G χ (MonoidAlgebra.single a 1) = a.val := by
  change groupAlgebraMap G χ (MonoidAlgebra.single a 1) = a.val
  rw [groupAlgebraMap_single,one_smul]

theorem groupAlgebraIso_inverse_single (a : M) :
    (groupAlgebraIso G χ).symm a.val = MonoidAlgebra.single a 1 := by
  rw [← groupAlgebraIso_single G χ a,AlgEquiv.symm_apply_apply]

/-- The canonical diagonal coproduct on this character group algebra. -/
def characterDelta : P →ₐ[k] P ⊗[k] P :=
  MonoidAlgebra.lift k _ M {
    toFun a := MonoidAlgebra.single a 1 ⊗ₜ[k] MonoidAlgebra.single a 1
    map_one' := by simp only [← MonoidAlgebra.one_def]; exact Algebra.TensorProduct.one_def.symm
    map_mul' a b := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul,MonoidAlgebra.single_mul_single,one_mul] }

def characterEpsilon : P →ₐ[k] k := MonoidAlgebra.lift k k M 1

def characterInverse : P →ₐ[k] P :=
  MonoidAlgebra.lift k P M ((MonoidAlgebra.of k M).comp (MulEquiv.inv M).toMonoidHom)

/-- The whole coproduct commutes with the algebra Iso. -/
theorem groupAlgebraIso_delta :
    (comultiplication (A := k) (algebra G χ)).comp (groupAlgebraIso G χ).toAlgHom =
      (Algebra.TensorProduct.map (groupAlgebraIso G χ).toAlgHom (groupAlgebraIso G χ).toAlgHom).comp
        (characterDelta G χ) := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis M k).ext
  intro a
  change comultiplication (A := k) (algebra G χ) (groupAlgebraIso G χ (MonoidAlgebra.single a 1)) = _
  rw [groupAlgebraIso_single]
  change comultiplication (A := k) (algebra G χ) a.val =
    (Algebra.TensorProduct.map (groupAlgebraIso G χ).toAlgHom (groupAlgebraIso G χ).toAlgHom)
      (characterDelta G χ (MonoidAlgebra.single a 1))
  simp only [characterDelta,MonoidAlgebra.lift_single,one_smul]
  change comultiplication (A := k) (algebra G χ) a.val =
    (Algebra.TensorProduct.map (groupAlgebraIso G χ).toAlgHom (groupAlgebraIso G χ).toAlgHom)
      (MonoidAlgebra.single a 1 ⊗ₜ[k] MonoidAlgebra.single a 1)
  rw [Algebra.TensorProduct.map_tmul]
  change comultiplication (A := k) (algebra G χ) a.val =
    groupAlgebraIso G χ (MonoidAlgebra.single a 1) ⊗ₜ[k]
      groupAlgebraIso G χ (MonoidAlgebra.single a 1)
  rw [groupAlgebraIso_single]
  have h := a.isGroupLikeElem_val.comul_eq_tmul_self
  change comultiplication (A := k) (algebra G χ) a.val = _ at h
  exact h

/-- The whole counit is the canonical augmentation. -/
theorem groupAlgebraIso_epsilon :
    (counit (A := k) (algebra G χ)).comp (groupAlgebraIso G χ).toAlgHom = characterEpsilon G χ := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis M k).ext
  intro a
  change counit (A := k) (algebra G χ) (groupAlgebraIso G χ (MonoidAlgebra.single a 1)) =
    characterEpsilon G χ (MonoidAlgebra.single a 1)
  rw [groupAlgebraIso_single]
  simp only [characterEpsilon,MonoidAlgebra.lift_single,one_smul,MonoidHom.one_apply]
  have h := a.isGroupLikeElem_val.counit_eq_one
  change counit (A := k) (algebra G χ) a.val = 1 at h
  exact h

/-- The whole inverse is the inverse on the character labels. -/
theorem groupAlgebraIso_inverse :
    (coinverse (A := k) (algebra G χ)).comp (groupAlgebraIso G χ).toAlgHom =
      (groupAlgebraIso G χ).toAlgHom.comp (characterInverse G χ) := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis M k).ext
  intro a
  change coinverse (A := k) (algebra G χ) (groupAlgebraIso G χ (MonoidAlgebra.single a 1)) = _
  rw [groupAlgebraIso_single]
  change coinverse (A := k) (algebra G χ) a.val =
    groupAlgebraIso G χ (characterInverse G χ (MonoidAlgebra.single a 1))
  simp only [characterInverse,MonoidAlgebra.lift_single,one_smul,MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe,MonoidAlgebra.of_apply,groupAlgebraIso_single]
  exact (congrArg (fun f => f a.val) (AffineHopf.antipode_eq_coinverse (k := k) (algebra G χ))).symm


/-- Both old generator families, as character labels. -/
def characterGenerator (a : Fin N × Bool) : M :=
  ⟨generator G χ a, generator_groupLike G χ a⟩

/-- Polynomial generation and independence force monoid generation of all characters. -/
theorem characterGenerator_closure :
    Submonoid.closure (Set.range (characterGenerator G χ)) = ⊤ := by
  let S := Submonoid.closure (Set.range (characterGenerator G χ))
  let V := S.map (GroupLike.valMonoidHom k (algebra G χ))
  have hg : Set.range (generator G χ) ⊆ (V : Set (algebra G χ)) := by
    rintro x ⟨a,rfl⟩
    exact ⟨characterGenerator G χ a,Submonoid.subset_closure (Set.mem_range_self a),rfl⟩
  have ht : Algebra.adjoin k (V : Set (algebra G χ)) = ⊤ :=
    top_unique ((generator_adjoin G χ).symm ▸ Algebra.adjoin_mono hg)
  have hs : Submodule.span k (GroupLike.val '' (S : Set M)) = ⊤ := by
    change Submodule.span k (V : Set (algebra G χ)) = ⊤
    have hv := Algebra.adjoin_eq_span (R := k) (s := (V : Set (algebra G χ)))
    rw [Submonoid.closure_eq] at hv
    rw [← hv,ht]
    rfl
  apply top_unique
  intro a _
  have ha : a.val ∈ Submodule.span k (GroupLike.val '' (S : Set M)) := by rw [hs]; trivial
  exact ((linearIndep_groupLikeVal.linearIndepOn (S : Set M)).mem_span_iff.mp ha)
    (linearIndep_groupLikeVal.linearIndepOn (insert a (S : Set M)))

/-- The character group is finitely generated, including zero coordinates. -/
theorem characterGroup_finitelyGenerated : IsMulFG M := by
  apply Monoid.isMulFG_iff_finite.mpr
  exact ⟨Set.range (characterGenerator G χ),Set.finite_range _,characterGenerator_closure G χ⟩

/-- Genuine integral image geometry rules out every nontrivial finite-order character. -/
theorem character_pow_eq_one [IsAlgClosed k] [IsDomain (algebra G χ)]
    (a : M) {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) : a = 1 := by
  apply GroupLike.val_injective
  change a.val = 1
  apply IntegralCharacterTorsion.eq_one_of_pow a.val hn
    (congrArg GroupLike.val h) (counit (A := k) (algebra G χ))
  exact a.isGroupLikeElem_val.counit_eq_one

/-- Characters are torsion-free. No smooth-kernel or representation-faithfulness input. -/
theorem characterGroup_torsionFree [IsAlgClosed k] [IsDomain (algebra G χ)] :
    IsMulTorsionFree M := by
  constructor
  intro n hn a b _ h
  have hx : (a * b⁻¹) ^ n = 1 := by rw [mul_pow,inv_pow,h,mul_inv_cancel]
  exact mul_inv_eq_one.mp (character_pow_eq_one G χ (a*b⁻¹) (Nat.pos_of_ne_zero hn) hx)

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
local instance diagonalGroupAlgebraScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance diagonalGroupAlgebraFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance diagonalGroupAlgebraToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc


local instance diagonalGroupAlgebraCharacter (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i


local instance diagonalGroupAlgebraImageGroup : GrpObj (AffineEtaleReduction.affine (A := K)
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  L.quotientFieldBorelDiagonalImageGroup D m hm K c hc

local notation "χ0" => L.quotientFieldBorelDiagonalCharacter D m hm K c hc
local notation "A0" => L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc
local instance diagonalGroupAlgebraImageBialgebra : Bialgebra K A0 :=
  { UnitCharacterImage.groupAlgebraImageBialgebra (B0).object χ0 with toAlgebra := inferInstance }
local instance diagonalGroupAlgebraImageHopf : HopfAlgebra K A0 :=
  { UnitCharacterImage.groupAlgebraImageHopf (B0).object χ0 with
    toBialgebra := inferInstance }
local instance diagonalGroupAlgebraImageCoalgebra : Coalgebra K A0 :=
  (inferInstance : Bialgebra K A0).toCoalgebra
local instance diagonalGroupAlgebraImageDomain : IsDomain (UnitCharacterImage.algebra (B0).object χ0) :=
  L.quotientFieldBorelDiagonalImageAlgebra_domain D m hm K c hc
local notation "M0" => GroupLike K A0

/-- Explicit character group algebra of same chosen-Borel image. -/
def quotientFieldBorelDiagonalGroupAlgebraIso : MonoidAlgebra K M0 ≃ₐ[K] A0 :=
  UnitCharacterImage.groupAlgebraIso (B0).object χ0

local instance diagonalGroupAlgebraLiteralBialgebra : Bialgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageBialgebra (B0).object χ0
local instance diagonalGroupAlgebraLiteralHopf : HopfAlgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageHopf (B0).object χ0
local instance diagonalGroupAlgebraLiteralCoalgebra : Coalgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageCoalgebra (B0).object χ0

/-- All THREE whole coordinate-operation triangles of this same Iso. -/
theorem quotientFieldBorelDiagonalGroupAlgebra_operations :
    (AffineEtaleReduction.comultiplication (A := K) A0).comp
      (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom =
        (Algebra.TensorProduct.map
          (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom
          (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom).comp
          (UnitCharacterImage.characterDelta (B0).object χ0) ∧
    (AffineEtaleReduction.counit (A := K) A0).comp
      (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom =
        UnitCharacterImage.characterEpsilon (B0).object χ0 ∧
    (AffineEtaleReduction.coinverse (A := K) A0).comp
      (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom =
        (L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc).toAlgHom.comp
          (UnitCharacterImage.characterInverse (B0).object χ0) := by
  exact ⟨UnitCharacterImage.groupAlgebraIso_delta (B0).object χ0,
    UnitCharacterImage.groupAlgebraIso_epsilon (B0).object χ0,
    UnitCharacterImage.groupAlgebraIso_inverse (B0).object χ0⟩

/-- Image geometry supplies finite generation and torsion-freeness. -/
theorem quotientFieldBorelDiagonalCharacters_finite_torsionFree :
    IsMulFG M0 ∧ IsMulTorsionFree M0 := by
  exact ⟨UnitCharacterImage.characterGroup_finitelyGenerated (B0).object χ0,
    UnitCharacterImage.characterGroup_torsionFree (B0).object χ0⟩

omit c hc in
/-- Same Borel supplies its reference basis and character algebra identification internally. -/
theorem quotientFieldBorelDiagonalGroupAlgebra_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    letI : Bialgebra K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
      { UnitCharacterImage.groupAlgebraImageBialgebra (B0).object
          (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) with toAlgebra := inferInstance }
    letI : Coalgebra K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
      (inferInstance : Bialgebra K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).toCoalgebra
    letI : HopfAlgebra K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) :=
      { UnitCharacterImage.groupAlgebraImageHopf (B0).object
          (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) with toBialgebra := inferInstance }
    ∃ e : MonoidAlgebra K (GroupLike K
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) ≃ₐ[K]
      L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc,
    IsMulFG (GroupLike K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) ∧
    IsMulTorsionFree (GroupLike K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) ∧
    ∀ a, e (MonoidAlgebra.single a 1) = a.val := by
  obtain ⟨N,c,hc,_,_⟩ := L.quotientFieldBorelDiagonalImage_exists D m hm K
  obtain ⟨hf,ht⟩ := L.quotientFieldBorelDiagonalCharacters_finite_torsionFree D m hm K c hc
  exact ⟨N,c,hc,L.quotientFieldBorelDiagonalGroupAlgebraIso D m hm K c hc,hf,ht,
    UnitCharacterImage.groupAlgebraIso_single (B0).object _⟩
end LocalDensityMass.BasedLattice
