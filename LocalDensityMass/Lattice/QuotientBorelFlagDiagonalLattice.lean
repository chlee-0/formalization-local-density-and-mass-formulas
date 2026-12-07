import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGroupAlgebra
import LocalDensityMass.Lattice.NormGroupReduction

/-! A finite integer lattice for the same diagonal image. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance latticeScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))
  [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left]
local instance latticeImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance latticeImageBialgebra : Bialgebra k (algebra G χ) :=
  { AffineHopf.bialgebra (k := k) (algebra G χ) with toAlgebra := inferInstance }
local instance latticeImageHopf : HopfAlgebra k (algebra G χ) :=
  { AffineHopf.hopf (k := k) (algebra G χ) with toBialgebra := latticeImageBialgebra G χ }
local instance latticeImageCoalgebra : Coalgebra k (algebra G χ) :=
  (latticeImageBialgebra G χ).toCoalgebra
local notation "M" => GroupLike k (algebra G χ)
local notation "P" => MonoidAlgebra k M


variable [hclosed : IsAlgClosed k] [hdomain : IsDomain (algebra G χ)]
include hclosed hdomain
local instance latticeCharacterFG : IsMulFG M := characterGroup_finitelyGenerated G χ
local instance latticeCharacterTF : IsMulTorsionFree M := characterGroup_torsionFree G χ
local instance latticeCharacterRoots : HasUniqueRoots M :=
  ⟨fun _ hn a b h => eq_of_pow_eq_pow_of_commute hn (Commute.all a b) h⟩
local instance latticeIntFinite : Module.Finite ℤ (Additive M) := inferInstance
local instance latticeIntTF : Module.IsTorsionFree ℤ (Additive M) := inferInstance
local instance latticeIntFree : Module.Free ℤ (Additive M) :=
  Module.free_of_finite_type_torsion_free'

/-- Finite integer rank of the same character group. -/
def latticeRank : ℕ := Module.finrank ℤ (Additive M)

/-- The finite integer basis is constructed, including rank zero. -/
def latticeBasis : Basis (Fin (latticeRank G χ)) ℤ (Additive M) :=
  Module.finBasis ℤ (Additive M)

/-- Character coordinates in the finite free integer lattice. -/
def latticeEquiv : M ≃* Multiplicative (Fin (latticeRank G χ) → ℤ) where
  toFun a := Multiplicative.ofAdd ((latticeBasis G χ).equivFun (Additive.ofMul a))
  invFun z := Additive.toMul ((latticeBasis G χ).equivFun.symm (Multiplicative.toAdd z))
  left_inv a := (latticeBasis G χ).equivFun.symm_apply_apply (Additive.ofMul a)
  right_inv z := (latticeBasis G χ).equivFun.apply_symm_apply (Multiplicative.toAdd z)
  map_mul' a b := (latticeBasis G χ).equivFun.map_add (Additive.ofMul a) (Additive.ofMul b)

theorem latticeEquiv_inverse (a : M) :
    (latticeEquiv G χ).symm (latticeEquiv G χ a) = a := (latticeEquiv G χ).symm_apply_apply a

theorem latticeEquiv_surjective (z : Multiplicative (Fin (latticeRank G χ) → ℤ)) :
    latticeEquiv G χ ((latticeEquiv G χ).symm z) = z := (latticeEquiv G χ).apply_symm_apply z

/-- Same image as the Laurent group algebra of the constructed integer lattice. -/
def laurentIso : MonoidAlgebra k (Multiplicative (Fin (latticeRank G χ) → ℤ)) ≃ₐ[k] algebra G χ :=
  (MonoidAlgebra.domCongr k k (latticeEquiv G χ).symm).trans (groupAlgebraIso G χ)

theorem laurentIso_single (z : Multiplicative (Fin (latticeRank G χ) → ℤ)) :
    laurentIso G χ (MonoidAlgebra.single z 1) = ((latticeEquiv G χ).symm z).val := by
  change groupAlgebraIso G χ
    (MonoidAlgebra.domCongr k k (latticeEquiv G χ).symm (MonoidAlgebra.single z 1)) = _
  rw [MonoidAlgebra.domCongr_single,groupAlgebraIso_single]


local notation "Zr" => Multiplicative (Fin (latticeRank G χ) → ℤ)
local notation "Rr" => MonoidAlgebra k Zr

/-- Literal diagonal coproduct of the Laurent lattice model. -/
def laurentDelta : Rr →ₐ[k] Rr ⊗[k] Rr :=
  MonoidAlgebra.lift k _ Zr {
    toFun z := MonoidAlgebra.single z 1 ⊗ₜ[k] MonoidAlgebra.single z 1
    map_one' := by simp only [← MonoidAlgebra.one_def]; exact Algebra.TensorProduct.one_def.symm
    map_mul' a b := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul,MonoidAlgebra.single_mul_single,one_mul] }

def laurentEpsilon : Rr →ₐ[k] k := MonoidAlgebra.lift k k Zr 1

def laurentInverse : Rr →ₐ[k] Rr :=
  MonoidAlgebra.lift k Rr Zr ((MonoidAlgebra.of k Zr).comp (MulEquiv.inv Zr).toMonoidHom)

/-- Whole coproduct triangle in finite integer coordinates. -/
theorem laurentIso_delta :
    (comultiplication (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom =
      (Algebra.TensorProduct.map (laurentIso G χ).toAlgHom (laurentIso G χ).toAlgHom).comp
        (laurentDelta G χ) := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis Zr k).ext
  intro z
  change comultiplication (A := k) (algebra G χ) (laurentIso G χ (MonoidAlgebra.single z 1)) =
    (Algebra.TensorProduct.map (laurentIso G χ).toAlgHom (laurentIso G χ).toAlgHom)
      (laurentDelta G χ (MonoidAlgebra.single z 1))
  rw [laurentIso_single]
  simp only [laurentDelta,MonoidAlgebra.lift_single,one_smul]
  change comultiplication (A := k) (algebra G χ) ((latticeEquiv G χ).symm z).val =
    (Algebra.TensorProduct.map (laurentIso G χ).toAlgHom (laurentIso G χ).toAlgHom)
      (MonoidAlgebra.single z 1 ⊗ₜ[k] MonoidAlgebra.single z 1)
  rw [Algebra.TensorProduct.map_tmul]
  change comultiplication (A := k) (algebra G χ) ((latticeEquiv G χ).symm z).val =
    laurentIso G χ (MonoidAlgebra.single z 1) ⊗ₜ[k] laurentIso G χ (MonoidAlgebra.single z 1)
  rw [laurentIso_single]
  exact ((latticeEquiv G χ).symm z).isGroupLikeElem_val.comul_eq_tmul_self

/-- Whole counit triangle. -/
theorem laurentIso_epsilon :
    (counit (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom = laurentEpsilon G χ := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis Zr k).ext
  intro z
  change counit (A := k) (algebra G χ) (laurentIso G χ (MonoidAlgebra.single z 1)) =
    laurentEpsilon G χ (MonoidAlgebra.single z 1)
  rw [laurentIso_single]
  simp only [laurentEpsilon,MonoidAlgebra.lift_single,one_smul,MonoidHom.one_apply]
  exact ((latticeEquiv G χ).symm z).isGroupLikeElem_val.counit_eq_one

/-- Whole inverse triangle. -/
theorem laurentIso_inverse :
    (coinverse (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom =
      (laurentIso G χ).toAlgHom.comp (laurentInverse G χ) := by
  apply AlgHom.toLinearMap_injective
  apply (MonoidAlgebra.basis Zr k).ext
  intro z
  change coinverse (A := k) (algebra G χ) (laurentIso G χ (MonoidAlgebra.single z 1)) =
    laurentIso G χ (laurentInverse G χ (MonoidAlgebra.single z 1))
  rw [laurentIso_single]
  simp only [laurentInverse,MonoidAlgebra.lift_single,one_smul,
    MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,MonoidAlgebra.of_apply]
  change coinverse (A := k) (algebra G χ) ((latticeEquiv G χ).symm z).val =
    laurentIso G χ (MonoidAlgebra.single (z⁻¹) 1)
  rw [laurentIso_single,map_inv]
  exact (congrArg (fun f => f ((latticeEquiv G χ).symm z).val)
    (AffineHopf.antipode_eq_coinverse (k := k) (algebra G χ))).symm

/-- Regular Scheme Iso, with contravariant maps. -/
def laurentSchemeIso : affine (A := k) (algebra G χ) ≅ affine (A := k) Rr :=
  Over.isoMk (Scheme.Spec.mapIso (laurentIso G χ).toRingEquiv.toCommRingCatIso.op)
    (by
      change Spec.map (CommRingCat.ofHom (laurentIso G χ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k Rr)) =
          Spec.map (CommRingCat.ofHom (algebraMap k (algebra G χ)))
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (laurentIso G χ).commutes x)

/-- Group on the same Laurent Scheme; its coordinate laws are below. -/
@[instance_reducible] def laurentGroup : GrpObj (affine (A := k) Rr) := GrpObj.ofIso (laurentSchemeIso G χ)
local instance latticeLaurentGroup : GrpObj (affine (A := k) Rr) := laurentGroup G χ

theorem laurentSchemeIso_groups :
    IsMonHom (laurentSchemeIso G χ).hom ∧ IsMonHom (laurentSchemeIso G χ).inv := by
  have : IsMonHom (laurentSchemeIso G χ).hom := CategoryTheory.isMonHom_ofIso _
  exact ⟨inferInstance,inferInstance⟩

/-- Every Scheme test retains both whole inverse equations. -/
theorem laurentSchemeIso_tests (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ affine (A := k) (algebra G χ)) (y : X ⟶ affine (A := k) Rr) :
    (x ≫ (laurentSchemeIso G χ).hom) ≫ (laurentSchemeIso G χ).inv = x ∧
    (y ≫ (laurentSchemeIso G χ).inv) ≫ (laurentSchemeIso G χ).hom = y := by simp


/-- Coordinate pullback through the Scheme Iso. -/
theorem laurent_coordinates_comp {T : Type u} [CommRing T] [Algebra k T]
    (x : affine (A := k) T ⟶ affine (A := k) (algebra G χ)) :
    coordinates Rr (x ≫ (laurentSchemeIso G χ).hom) =
      (coordinates (algebra G χ) x).comp (laurentIso G χ).toAlgHom := by
  change coordinates Rr (x ≫ affineMap (laurentIso G χ).toAlgHom) = _
  conv_lhs => rw [← affineMap_coordinates (algebra G χ) x]
  rw [← affineMap_comp,coordinates_affineMap]

/-- The transported group has the canonical whole Laurent coproduct. -/
theorem laurent_delta : comultiplication (A := k) Rr = laurentDelta G χ := by
  have : IsMonHom (laurentSchemeIso G χ).hom := (laurentSchemeIso_groups G χ).1
  let l : affine (A := k) ((algebra G χ) ⊗[k] (algebra G χ)) ⟶ affine (A := k) (algebra G χ) :=
    affineMap Algebra.TensorProduct.includeLeft
  let r : affine (A := k) ((algebra G χ) ⊗[k] (algebra G χ)) ⟶ affine (A := k) (algebra G χ) :=
    affineMap Algebra.TensorProduct.includeRight
  have h := congrArg (coordinates Rr) (MonObj.mul_comp l r (laurentSchemeIso G χ).hom)
  rw [laurent_coordinates_comp] at h
  conv_rhs at h => rw [coordinates_mul,laurent_coordinates_comp,laurent_coordinates_comp]
  have hc : Algebra.TensorProduct.lift
      ((coordinates (algebra G χ) l).comp (laurentIso G χ).toAlgHom)
      ((coordinates (algebra G χ) r).comp (laurentIso G χ).toAlgHom)
      (fun _ _ => Commute.all _ _) =
    Algebra.TensorProduct.map (laurentIso G χ).toAlgHom (laurentIso G χ).toAlgHom := by
    ext x <;> simp [l,r,coordinates_affineMap]
  rw [hc] at h
  change (comultiplication (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom = _ at h
  have he := h.symm.trans (laurentIso_delta G χ)
  apply AlgHom.ext
  intro z
  apply (Algebra.TensorProduct.congr (laurentIso G χ) (laurentIso G χ)).injective
  exact AlgHom.congr_fun he z

/-- The Laurent group has the canonical whole counit. -/
theorem laurent_epsilon : counit (A := k) Rr = laurentEpsilon G χ := by
  have : IsMonHom (laurentSchemeIso G χ).hom := (laurentSchemeIso_groups G χ).1
  have he : (1 : affine (A := k) k ⟶ affine (A := k) (algebra G χ)) ≫
      (laurentSchemeIso G χ).hom = 1 := MonObj.one_comp _
  have h := congrArg (coordinates Rr) he
  rw [laurent_coordinates_comp] at h
  change (counit (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom = counit (A := k) Rr at h
  exact h.symm.trans (laurentIso_epsilon G χ)

/-- The Laurent group has the canonical whole inverse. -/
theorem laurent_inverse : coinverse (A := k) Rr = laurentInverse G χ := by
  have : IsMonHom (laurentSchemeIso G χ).hom := (laurentSchemeIso_groups G χ).1
  have h := congrArg (coordinates Rr)
    (GrpObj.inv_comp (𝟙 (affine (A := k) (algebra G χ))) (laurentSchemeIso G χ).hom)
  rw [laurent_coordinates_comp] at h
  conv_rhs at h => rw [coordinates_inv,laurent_coordinates_comp]
  rw [AffineGroupCoalgebra.coordinates_id,AlgHom.id_comp] at h
  change (coinverse (A := k) (algebra G χ)).comp (laurentIso G χ).toAlgHom =
    (laurentIso G χ).toAlgHom.comp (coinverse (A := k) Rr) at h
  have he := h.symm.trans (laurentIso_inverse G χ)
  apply AlgHom.ext
  intro z
  apply (laurentIso G χ).injective
  exact AlgHom.congr_fun he z

/-- The projection retains its regular triangle into the lattice model. -/
theorem laurent_projection_triangle :
    projection G χ ≫ (laurentSchemeIso G χ).hom =
      (NaiveOrthogonal.affineOverHomEquiv (A := k) Rr G).symm
        ((algebra G χ).val.comp (laurentIso G χ).toAlgHom) := by
  apply (NaiveOrthogonal.affineOverHomEquiv (A := k) Rr G).injective
  rw [Equiv.apply_symm_apply]
  change (NaiveOrthogonal.affineOverHomEquiv (A := k) Rr G)
    (projection G χ ≫ affineMap (laurentIso G χ).toAlgHom) = _
  rw [ComponentAffine.coordinates_spec_comp,projection_coordinates]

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
local instance diagonalLatticeScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance diagonalLatticeFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance diagonalLatticeToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc


local instance diagonalLatticeCharacter (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i


local instance diagonalLatticeImageGroup : GrpObj (AffineEtaleReduction.affine (A := K)
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  L.quotientFieldBorelDiagonalImageGroup D m hm K c hc

local notation "χ0" => L.quotientFieldBorelDiagonalCharacter D m hm K c hc
local notation "A0" => L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc
local instance diagonalLatticeImageBialgebra : Bialgebra K A0 :=
  { UnitCharacterImage.groupAlgebraImageBialgebra (B0).object χ0 with toAlgebra := inferInstance }
local instance diagonalLatticeImageHopf : HopfAlgebra K A0 :=
  { UnitCharacterImage.groupAlgebraImageHopf (B0).object χ0 with
    toBialgebra := inferInstance }
local instance diagonalLatticeImageCoalgebra : Coalgebra K A0 :=
  (inferInstance : Bialgebra K A0).toCoalgebra
local instance diagonalLatticeImageDomain : IsDomain (UnitCharacterImage.algebra (B0).object χ0) :=
  L.quotientFieldBorelDiagonalImageAlgebra_domain D m hm K c hc
local notation "M0" => GroupLike K A0

local instance diagonalLatticeLiteralBialgebra : Bialgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageBialgebra (B0).object χ0
local instance diagonalLatticeLiteralHopf : HopfAlgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageHopf (B0).object χ0
local instance diagonalLatticeLiteralCoalgebra : Coalgebra K (UnitCharacterImage.algebra (B0).object χ0) :=
  UnitCharacterImage.groupAlgebraImageCoalgebra (B0).object χ0

local notation "r0" => (UnitCharacterImage.latticeRank (BorelSubgroup.Candidate.object B0) χ0)
local notation "R0" => MonoidAlgebra K (Multiplicative (Fin r0 → ℤ))
local instance diagonalLatticeLaurentGroup : GrpObj (AffineEtaleReduction.affine (A := K) R0) :=
  UnitCharacterImage.laurentGroup (B0).object χ0

/-- Finite INTEGER basis of same image character group. -/
def quotientFieldBorelDiagonalLatticeBasis : Basis (Fin r0) ℤ (Additive M0) :=
  UnitCharacterImage.latticeBasis (B0).object χ0

/-- Same image has a regular Laurent-model Iso. -/
def quotientFieldBorelDiagonalLaurentIso :
    AffineEtaleReduction.affine (A := K) A0 ≅ AffineEtaleReduction.affine (A := K) R0 :=
  UnitCharacterImage.laurentSchemeIso (B0).object χ0

/-- Both group maps, all THREE canonical whole coordinate operations and projection. -/
theorem quotientFieldBorelDiagonalLaurent_operations :
    IsMonHom (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom ∧
    IsMonHom (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).inv ∧
    AffineEtaleReduction.comultiplication (A := K) R0 =
      UnitCharacterImage.laurentDelta (B0).object χ0 ∧
    AffineEtaleReduction.counit (A := K) R0 = UnitCharacterImage.laurentEpsilon (B0).object χ0 ∧
    AffineEtaleReduction.coinverse (A := K) R0 = UnitCharacterImage.laurentInverse (B0).object χ0 ∧
    L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom =
      (NaiveOrthogonal.affineOverHomEquiv (A := K) R0 (B0).object).symm
        ((A0).val.comp (UnitCharacterImage.laurentIso (B0).object χ0).toAlgHom) := by
  obtain ⟨h₁,h₂⟩ := UnitCharacterImage.laurentSchemeIso_groups (B0).object χ0
  exact ⟨h₁,h₂,UnitCharacterImage.laurent_delta (B0).object χ0,
    UnitCharacterImage.laurent_epsilon (B0).object χ0,
    UnitCharacterImage.laurent_inverse (B0).object χ0,
    UnitCharacterImage.laurent_projection_triangle (B0).object χ0⟩

/-- Every Scheme test keeps both whole inverse equations. -/
theorem quotientFieldBorelDiagonalLaurent_tests
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ AffineEtaleReduction.affine (A := K) A0)
    (y : X ⟶ AffineEtaleReduction.affine (A := K) R0) :
    (x ≫ (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom) ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).inv = x ∧
    (y ≫ (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).inv) ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom = y := by
  exact UnitCharacterImage.laurentSchemeIso_tests (B0).object χ0 X x y

/-- The projection into this Laurent group remains flat and surjective. -/
theorem quotientFieldBorelDiagonalLaurent_projection :
    Flat ((L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom).left) ∧
    Surjective ((L.quotientFieldBorelDiagonalImageProjection D m hm K c hc ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom).left) := by
  obtain ⟨hf,hs⟩ := L.quotientFieldBorelDiagonalImageProjection_flat_surjective D m hm K c hc
  have : Flat (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left := hf
  have : Surjective (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left := hs
  change Flat ((L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left ≫
    (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom.left) ∧
    Surjective ((L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left ≫
    (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom.left)
  exact ⟨inferInstance,inferInstance⟩

/-- The same whole old joint kernel remains the exact all-Scheme unit fibre in Laurent coordinates. -/
theorem quotientFieldBorelDiagonalLaurent_kernel
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object) :
    (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom = 1 ↔
    ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
      q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
        p ≫ L.quotientFieldBorelFlagToClosed D m hm K := by
  have : IsMonHom (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom :=
    (L.quotientFieldBorelDiagonalLaurent_operations D m hm K c hc).1
  have h : (p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc) ≫
      (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom = 1 ↔
      p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc = 1 := by
    rw [← MonObj.one_comp (X := X) (L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc).hom,
      cancel_mono]
  exact Iff.trans h (L.quotientFieldBorelDiagonalImage_kernel_iff D m hm K c hc X p)

omit c hc in
/-- Same chosen Borel supplies its finite integer basis and Laurent group Iso. -/
theorem quotientFieldBorelDiagonalLattice_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    let χ := L.quotientFieldBorelDiagonalCharacter D m hm K c hc
    letI : IsDomain (UnitCharacterImage.algebra (B0).object χ) :=
      L.quotientFieldBorelDiagonalImageAlgebra_domain D m hm K c hc
    letI : Coalgebra K (UnitCharacterImage.algebra (B0).object χ) :=
      UnitCharacterImage.latticeImageCoalgebra (B0).object χ
    let r := UnitCharacterImage.latticeRank (B0).object χ
    letI := UnitCharacterImage.laurentGroup (B0).object χ
    Nonempty (Basis (Fin r) ℤ (Additive (GroupLike K (UnitCharacterImage.algebra (B0).object χ)))) ∧
    ∃ e : AffineEtaleReduction.affine (A := K)
        (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) ≅
        AffineEtaleReduction.affine (A := K) (MonoidAlgebra K (Multiplicative (Fin r → ℤ))),
      IsMonHom e.hom ∧ IsMonHom e.inv := by
  obtain ⟨N,c,hc,_,_⟩ := L.quotientFieldBorelDiagonalImage_exists D m hm K
  obtain ⟨h₁,h₂,_,_,_,_⟩ := L.quotientFieldBorelDiagonalLaurent_operations D m hm K c hc
  exact ⟨N,c,hc,⟨⟨UnitCharacterImage.latticeBasis (B0).object _⟩,
    L.quotientFieldBorelDiagonalLaurentIso D m hm K c hc,h₁,h₂⟩⟩
end LocalDensityMass.BasedLattice
