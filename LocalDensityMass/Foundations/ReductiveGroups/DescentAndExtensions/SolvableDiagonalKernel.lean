import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelQuotientGeometry
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ReducedBorelIntersection
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Invariants.UnitriangularPowerExponent

/-! The literal kernel of the split diagonal projection of the reduced Borel
intersection. Its retraction proves connectedness and reducedness, and its
closed unitriangular embedding retains the whole kernel scheme. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SolvableDiagonalKernel

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

section Retraction

variable {k : Type u} [Field k]
  {D E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D] [GrpObj E]
  (q : D ⟶ E) [IsMonHom q]

/-- The ordered difference along a section retracts onto the unit fibre. -/
theorem exists_kernelRetraction (s : E ⟶ D) [IsMonHom s] (hs : s ≫ q = 𝟙 E) :
    ∃ r : D ⟶ GroupSchemeKernel.object q, GroupSchemeKernel.inclusion q ≫ r = 𝟙 _ := by
  let d : D ⟶ D := 𝟙 D * (q ≫ s)⁻¹
  have hd : d ≫ q = 1 := by
    dsimp only [d]
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp, Category.assoc,
      hs, Category.comp_id, mul_inv_cancel]
  refine ⟨GroupSchemeKernel.lift q d hd, ?_⟩
  letI := GroupSchemeKernel.inclusion_mono q
  apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
  rw [Category.assoc, GroupSchemeKernel.lift_inclusion, Category.id_comp]
  dsimp only [d]
  rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc,
    GroupSchemeKernel.inclusion_identity, MonObj.one_comp, inv_one, mul_one]

/-- Connectedness descends along a scheme retraction. -/
theorem connectedSpace_of_retraction {X Y : Over (NaiveOrthogonal.Base (A := k))}
    [ConnectedSpace X.left] (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) :
    ConnectedSpace Y.left := by
  have hs : Function.Surjective r.left := by
    intro y
    refine ⟨i.left y, ?_⟩
    have hy := congrArg (fun f : Y ⟶ Y => f.left y) h
    rw [Over.comp_left, Over.id_left, Scheme.Hom.comp_apply] at hy
    exact hy
  exact hs.connectedSpace r.left.continuous

/-- Pullback along a scheme retraction embeds the retract's coordinate ring. -/
theorem isReduced_of_retraction {X Y : Over (NaiveOrthogonal.Base (A := k))}
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) :
    _root_.IsReduced (NaiveOrthogonal.globalRing Y) := by
  apply isReduced_of_injective r.left.appTop.hom
  apply Function.LeftInverse.injective (g := i.left.appTop.hom)
  intro y
  simpa only [Over.comp_left, Over.id_left, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop,
    CommRingCat.comp_apply, CommRingCat.id_apply]
    using congrArg (fun f : Y ⟶ Y => f.left.appTop.hom y) h

end Retraction

section Quotient

variable {k : Type u} [Field k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) {I P : HopfIdeal k G}

local notation "Q[" J "]" => affine (A := k) (FiniteTypeCommHopfAlgCat.quotient G J)

/-- The inclusion of the larger ideal's closed subgroup into the smaller ideal's subgroup. -/
def quotientInclusion (hIP : I ≤ P) : Q[P] ⟶ Q[I] :=
  affineMap (_root_.CommHopfAlgCat.quotientMapOfLe G.obj hIP).hom.toAlgHom

theorem quotientInclusion_isMonHom (hIP : I ≤ P) : IsMonHom (quotientInclusion G hIP) := by
  let f := (_root_.CommHopfAlgCat.quotientMapOfLe G.obj hIP).hom
  exact LocalDensityMass.Foundations.ReductiveGroups.isMonHom_affineMap_of_bialgHom _ _ f.toAlgHom
    (BialgHom.counitAlgHom_comp f) (BialgHom.map_comp_comulAlgHom f).symm

theorem quotientInclusion_closed (hIP : I ≤ P) :
    IsClosedImmersion (quotientInclusion G hIP).left :=
  IsClosedImmersion.spec_of_surjective _
    (_root_.CommHopfAlgCat.quotientMapOfLe_surjective G.obj hIP)

variable [IsAlgClosed k] [CharP k 2]

local instance quotientAffine : IsAffine (Q[P]).left := BorelQuotientGeometry.isAffine G P
local instance quotientFinite : LocallyOfFiniteType (Q[P]).hom :=
  BorelQuotientGeometry.locallyOfFiniteType G P
local instance quotientCoordinateGroup :
    GrpObj (affine (A := k) (NaiveOrthogonal.globalRing (Q[P]))) :=
  AffineCoordinateModel.coordinateGroup k (Q[P])
local instance quotientCoordinateFinite :
    Algebra.FiniteType k (NaiveOrthogonal.globalRing (Q[P])) :=
  AffineCoordinateModel.coordinateFinite k (Q[P])
local instance scalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance unitriangularGroup (n : ℕ) : GrpObj (Unitriangular.object k n) :=
  Unitriangular.groupObject k n

/-- The split diagonal projection, whole kernel and acting inclusion into the larger subgroup. -/
abbrev SplitDiagonalKernel (hIP : I ≤ P) : Prop :=
    ∃ (n m : ℕ) (E : Over (NaiveOrthogonal.Base (A := k))) (eGroup : GrpObj E),
      letI := eGroup
      ∃ (_ : E ≅ affine (A := k) (MonoidAlgebra k (Multiplicative (Fin m → ℤ))))
        (q : Q[P] ⟶ E) (qGroup : IsMonHom q),
        letI := qGroup
        letI := GroupSchemeKernel.groupObject q
        ∃ (s : E ⟶ Q[P]) (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k n),
          IsMonHom s ∧ s ≫ q = 𝟙 E ∧
          IsMonHom f ∧ IsClosedImmersion f.left ∧
          IsAffine (GroupSchemeKernel.object q).left ∧
          LocallyOfFiniteType (GroupSchemeKernel.object q).hom ∧
          ConnectedSpace (GroupSchemeKernel.object q).left ∧
          _root_.IsReduced (NaiveOrthogonal.globalRing (GroupSchemeKernel.object q)) ∧
          (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object q),
            x ^ (2 ^ n) = 1) ∧
          IsMonHom (GroupSchemeKernel.inclusion q ≫ quotientInclusion G hIP) ∧
          IsClosedImmersion (GroupSchemeKernel.inclusion q ≫ quotientInclusion G hIP).left

/-- Construct the split diagonal kernel from the triangular coordinate representation. -/
theorem exists_splitDiagonalKernel (hIP : I ≤ P) (hP : HopfIdeal.IsBorelCandidate k G P) :
    SplitDiagonalKernel G hIP := by
  letI := BorelQuotientGeometry.smooth hP
  letI := BorelQuotientGeometry.connectedSpace hP
  letI := BorelQuotientGeometry.points_isSolvable hP
  obtain ⟨n, c, ht, σ, hσm, _, _, hσ⟩ := BorelQuotientGeometry.exists_torus_section G P hP
  let b := AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing (Q[P]))
  let ρ := SchemeLinear.coordinateRepresentation k (Q[P])
  let χ := TriangularCharacters.character (Q[P]) b c ρ ht
  letI : ∀ i, IsMonHom (χ i) := TriangularCharacters.character_isMonHom (Q[P]) b c ρ ht
  letI := UnitCharacterImage.group (Q[P]) χ
  letI : IsDomain (UnitCharacterImage.algebra (Q[P]) χ) :=
    GenericTorusSection.algebra_isDomain (Q[P]) c ht
  letI := UnitCharacterImage.laurentGroup (Q[P]) χ
  let E := affine (A := k) (UnitCharacterImage.algebra (Q[P]) χ)
  let q : Q[P] ⟶ E := UnitCharacterImage.projection (Q[P]) χ
  letI : IsMonHom q := UnitCharacterImage.projection_group (Q[P]) χ
  letI := GroupSchemeKernel.groupObject q
  let e := UnitCharacterImage.laurentSchemeIso (Q[P]) χ
  let s : E ⟶ Q[P] := e.hom ≫ σ
  letI : IsMonHom e.hom := (UnitCharacterImage.laurentSchemeIso_groups (Q[P]) χ).1
  letI := hσm
  have hs : s ≫ q = 𝟙 E := by
    have hσ' : σ ≫ q = e.inv := hσ
    dsimp only [s]
    rw [Category.assoc, hσ', Iso.hom_inv_id]
  letI : IsClosedImmersion ρ.morphism.left := SchemeLinear.coordinateRepresentation_closed (Q[P])
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, _⟩ :=
    TriangularCharacters.image_kernel_closed_factor (Q[P]) b c ρ ht
  letI := hfm
  letI := hfc
  haveI : IsMonHom s := by
    change IsMonHom (e.hom ≫ σ)
    infer_instance
  obtain ⟨r, hr⟩ := exists_kernelRetraction q s hs
  obtain ⟨ha, hft⟩ := GroupSchemeKernel.geometry q
  letI : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G P) :=
    (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  letI : _root_.IsReduced (FiniteTypeCommHopfAlgCat.quotient G P) :=
    TauCeti.isReduced_of_smooth k _
  let eΓ := NaiveOrthogonal.affineGlobalEquiv (A := k) (FiniteTypeCommHopfAlgCat.quotient G P)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing (Q[P])) :=
    isReduced_of_injective eΓ.toRingEquiv eΓ.injective
  letI := GroupSchemeKernel.inclusion_isMonHom q
  letI := GroupSchemeKernel.inclusion_closed q
  letI := quotientInclusion_isMonHom G hIP
  letI := quotientInclusion_closed G hIP
  refine ⟨n, UnitCharacterImage.latticeRank (Q[P]) χ, E, inferInstance, e, q, inferInstance,
    s, f, inferInstance, hs, hfm, hfc, ha, hft, connectedSpace_of_retraction _ r hr,
    isReduced_of_retraction _ r hr, Unitriangular.embedding_twoPower _ n f, ?_, ?_⟩
  · infer_instance
  · change IsClosedImmersion ((GroupSchemeKernel.inclusion q).left ≫ (quotientInclusion G hIP).left)
    infer_instance

end Quotient

/-- Bind the construction to the whole intersection of the Borels containing the torus. -/
theorem exists_borelIntersectionDiagonalKernel {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) (T : HopfIdeal k G)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    SplitDiagonalKernel G (ReducedBorelIntersection.intersectionHopfIdeal_le_reducedIdentity G T) := by
  obtain ⟨B, hBT, hB⟩ := HopfIdeal.exists_isBorelOverAlgClosed_le_of_torus G (I := T)
    ((HopfIdeal.isMaximalTorus_iff k G.obj T).mp hT).1
  exact exists_splitDiagonalKernel G _
    (ReducedBorelIntersection.reducedIdentity_isBorelCandidate G T ⟨B, hB, hBT⟩)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SolvableDiagonalKernel
