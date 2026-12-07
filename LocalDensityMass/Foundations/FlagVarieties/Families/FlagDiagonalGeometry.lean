import LocalDensityMass.Lattice.QuotientBorelFlagDiagonalBasis
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat

/-! Geometry and faithful flatness of the same diagonal image.
The source supplies reducedness/integrality. The whole kernel is retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.UnitCharacterImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance geometryScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))

/-- The projection has the whole range inclusion as coordinates. -/
theorem projection_coordinates :
    NaiveOrthogonal.affineOverHomEquiv (algebra G χ) G (projection G χ) = (algebra G χ).val :=
  (NaiveOrthogonal.affineOverHomEquiv (algebra G χ) G).apply_symm_apply _

/-- A reduced coordinate ring makes the same range reduced. -/
theorem algebra_reduced [_root_.IsReduced (NaiveOrthogonal.globalRing G)] :
    _root_.IsReduced (algebra G χ) := isReduced_of_injective (algebra G χ).val Subtype.val_injective

/-- An domain makes the same range a domain. -/
theorem algebra_domain [IsDomain (NaiveOrthogonal.globalRing G)] : IsDomain (algebra G χ) := inferInstance

/-- The same affine image is integral, without replacing its defining ideal. -/
theorem image_integral [IsDomain (NaiveOrthogonal.globalRing G)] :
    IsIntegral (affine (A := k) (algebra G χ)).left := inferInstanceAs (IsIntegral (Spec _))

/-- Integrality supplies connectedness of the same image. -/
theorem image_connected [IsDomain (NaiveOrthogonal.globalRing G)] :
    ConnectedSpace (affine (A := k) (algebra G χ)).left := by
  let := image_integral G χ
  infer_instance

/-- Injective whole coordinates give the dense projection, before flatness. -/
theorem projection_dense [IsAffine G.left] : DenseRange (projection G χ).left :=
  InjectiveFieldCoordinates.lattice_dense (projection G χ) (by
    rw [projection_coordinates]
    exact Subtype.val_injective)

variable [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left]
local instance geometryImageGroup : GrpObj (affine (A := k) (algebra G χ)) := group G χ
local instance geometryImageAffine : IsAffine (affine (A := k) (algebra G χ)).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance geometryImageFiniteType : LocallyOfFiniteType (affine (A := k) (algebra G χ)).hom := by
  let := finiteType G χ
  exact (FaithfulAffineEqualizer.geometry k (algebra G χ) inferInstance).2
local instance geometryProjectionGroup : IsMonHom (projection G χ) := projection_group G χ

/-- Reduced coordinates and the image group supply smoothness internally. -/
theorem image_smooth [IsAlgClosed k] [_root_.IsReduced (NaiveOrthogonal.globalRing G)] :
    Smooth (affine (A := k) (algebra G χ)).hom := by
  let := algebra_reduced G χ
  let : IsReduced (affine (A := k) (algebra G χ)).left := inferInstanceAs (IsReduced (Spec _))
  exact AffineReducedField.smooth _

variable [IsAlgClosed k] [_root_.IsReduced (NaiveOrthogonal.globalRing G)]
  [LocallyOfFiniteType G.hom]

/-- The whole projection is flat and surjective. No kernel smoothness is used. -/
theorem projection_flat_surjective : Flat (projection G χ).left ∧ Surjective (projection G χ).left := by
  let := image_smooth G χ
  exact InjectiveSmoothTargetGroupFlat.flat_surjective (algebra G χ) (projection G χ) (by
    rw [projection_coordinates]
    exact Subtype.val_injective)

/-- The inclusion into the coordinate ring is faithfully flat. -/
theorem projection_coordinates_faithfullyFlat : (algebra G χ).val.toRingHom.FaithfullyFlat := by
  obtain ⟨hf,hs⟩ := projection_flat_surjective G χ
  have h := InjectiveFieldCoordinates.faithfullyFlat (projection G χ) hf hs
  rwa [projection_coordinates] at h

/-- The whole Gamma pullback of the regular projection is faithfully flat. -/
theorem projection_gamma_faithfullyFlat :
    (NaiveOrthogonal.globalPullback (projection G χ)).toRingHom.FaithfullyFlat := by
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (projection G χ).left).mp
    (projection_flat_surjective G χ)

/-- Every Scheme base change retains flatness and surjectivity, including empty tests. -/
theorem projection_baseChange (X : Scheme.{u})
    (f : X ⟶ (affine (A := k) (algebra G χ)).left) :
    Flat (pullback.snd (projection G χ).left f) ∧ Surjective (pullback.snd (projection G χ).left f) := by
  obtain ⟨hf,hs⟩ := projection_flat_surjective G χ
  let : Flat (projection G χ).left := hf
  let : Surjective (projection G χ).left := hs
  exact ⟨inferInstance,inferInstance⟩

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
local instance diagonalGeometryScalarGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local notation "B0" => L.quotientFieldBorel D m hm K
local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local instance diagonalGeometryFlagGroup : GrpObj (L.quotientFieldFlagClosedObject D m hm K s0) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s0
local instance diagonalGeometryToClosedGroup : IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  L.quotientFieldBorelFlagToClosed_group D m hm K
variable {N : ℕ} (c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
    L.quotientFieldBorelChevalleyFlag D m hm K)

include c hc


local instance diagonalGeometryCharacter (i : Fin N) :
    IsMonHom (L.quotientFieldBorelDiagonalCharacter D m hm K c hc i) :=
  L.quotientFieldBorelDiagonalCharacter_group D m hm K c hc i


local instance diagonalGeometrySourceFiniteType : LocallyOfFiniteType (B0).object.hom := by
  rw [← (B0).inclusion.w]
  infer_instance
local instance diagonalGeometrySourceDomain : IsDomain (NaiveOrthogonal.globalRing (B0).object) := by
  let : IsIntegral (B0).object.left := BorelSubgroup.integral
    (L.quotientFieldIncidenceGroup D m hm K) (B0)
  infer_instance
local instance diagonalGeometryImageGroup : GrpObj (AffineEtaleReduction.affine (A := K)
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) :=
  L.quotientFieldBorelDiagonalImageGroup D m hm K c hc

/-- Same Borel geometry makes its same diagonal image algebra a domain. -/
theorem quotientFieldBorelDiagonalImageAlgebra_domain :
    IsDomain (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) := by
  exact UnitCharacterImage.algebra_domain (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- Affine finite-type, integral, connected, smooth and commutative geometry of same image. -/
theorem quotientFieldBorelDiagonalImage_group_geometry :
    Algebra.FiniteType K (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc) ∧
    IsIntegral (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).left ∧
    ConnectedSpace (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).left ∧
    Smooth (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).hom ∧
    IsCommMonObj (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) := by
  exact ⟨UnitCharacterImage.finiteType (B0).object _,
    UnitCharacterImage.image_integral (B0).object _,UnitCharacterImage.image_connected (B0).object _,
    UnitCharacterImage.image_smooth (B0).object _,
    L.quotientFieldBorelDiagonalImage_commutative D m hm K c hc⟩

/-- The same projection is actually flat and scheme-surjective. -/
theorem quotientFieldBorelDiagonalImageProjection_flat_surjective :
    Flat (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left ∧
    Surjective (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left := by
  exact UnitCharacterImage.projection_flat_surjective (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- The diagonal image inclusion into Gamma(B) is faithfully flat. -/
theorem quotientFieldBorelDiagonalImage_coordinates_faithfullyFlat :
    (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc).val.toRingHom.FaithfullyFlat := by
  exact UnitCharacterImage.projection_coordinates_faithfullyFlat (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- The whole projection's Gamma pullback is faithfully flat. -/
theorem quotientFieldBorelDiagonalImageProjection_faithfullyFlat :
    (NaiveOrthogonal.globalPullback
      (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc)).toRingHom.FaithfullyFlat := by
  exact UnitCharacterImage.projection_gamma_faithfullyFlat (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc)

/-- Every Scheme base change of same projection is flat and surjective. -/
theorem quotientFieldBorelDiagonalImageProjection_baseChange
    (X : Scheme.{u}) (f : X ⟶ (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).left) :
    Flat (pullback.snd (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left f) ∧
    Surjective (pullback.snd (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left f) := by
  exact UnitCharacterImage.projection_baseChange (B0).object
    (L.quotientFieldBorelDiagonalCharacter D m hm K c hc) X f

omit c hc in
/-- Same chosen Borel supplies its basis, image geometry and faithfully flat projection internally. -/
theorem quotientFieldBorelDiagonalImageGeometry_exists :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s0,
    letI := L.quotientFieldBorelDiagonalImageGroup D m hm K c hc
    IsIntegral (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).left ∧
    Smooth (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)).hom ∧
    IsCommMonObj (AffineEtaleReduction.affine (A := K)
      (L.quotientFieldBorelDiagonalImageAlgebra D m hm K c hc)) ∧
    Flat (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left ∧
    Surjective (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc).left ∧
    (NaiveOrthogonal.globalPullback
      (L.quotientFieldBorelDiagonalImageProjection D m hm K c hc)).toRingHom.FaithfullyFlat ∧
    ∀ (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ (B0).object),
      p ≫ L.quotientFieldBorelDiagonalImageProjection D m hm K c hc = 1 ↔
      ∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).object,
        q ≫ (L.quotientFieldFlagJointKernel D m hm K s0 c hc).inclusion =
          p ≫ L.quotientFieldBorelFlagToClosed D m hm K := by
  obtain ⟨N,c,hc,_,_⟩ := L.quotientFieldBorelDiagonalImage_exists D m hm K
  obtain ⟨_,hi,_,hs,hcmm⟩ := L.quotientFieldBorelDiagonalImage_group_geometry D m hm K c hc
  obtain ⟨hf,hp⟩ := L.quotientFieldBorelDiagonalImageProjection_flat_surjective D m hm K c hc
  exact ⟨N,c,hc,hi,hs,hcmm,hf,hp,
    L.quotientFieldBorelDiagonalImageProjection_faithfullyFlat D m hm K c hc,
    L.quotientFieldBorelDiagonalImage_kernel_iff D m hm K c hc⟩
end LocalDensityMass.BasedLattice
