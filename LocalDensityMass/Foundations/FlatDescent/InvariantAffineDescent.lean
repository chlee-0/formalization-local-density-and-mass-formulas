import LocalDensityMass.Foundations.FlatDescent.FaithfulAffineEqualizer
import LocalDensityMass.Foundations.FlatDescent.InvariantFinitePieceFaithfulFlatness

/-! Whole affine faithfully-flat descent identifies same invariant B
with its selected finite Hopf piece. All old operations and maps
are retained. This does not identify the kernel with U⁰ or prove an fppf quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] invariantDeltaRing invariantDeltaAlgebra
  invariantDeltaAddCommMonoid invariantDeltaModule
  finitePieceRing finitePieceAlgebra finitePieceAddCommMonoid finitePieceModule
local instance descentG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance descentG0Affine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance descentBGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm)) :=
  L.identityRightInvariantGroup D m hm
local instance descentBAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance descentCGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm))) :=
  L.identityInvariantFinitePieceGroup D m hm _
local instance descentBNominalGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance descentCNominalGroup : GrpObj (L.identityInvariantFinitePieceObject D m hm
    (L.identityInvariantStablePieceIndex D m hm)) := L.identityInvariantFinitePieceGroup D m hm _
local instance descentPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm
local instance descentCHom : IsMonHom (L.identityInvariantFinitePieceSourceMap D m hm
    (L.identityInvariantStablePieceIndex D m hm)) :=
  L.identityInvariantFinitePieceSourceMap_isMonHom D m hm _

private abbrev descentPiAffine : L.identityKernelObject D m ⟶
    AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm) :=
  L.identityRightInvariantProjection D m hm
local instance descentPiAffineHom : IsMonHom (L.descentPiAffine D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm

private abbrev descentPieceAffine : L.identityKernelObject D m ⟶
    AffineEtaleReduction.affine (A := κ) (L.identityInvariantFinitePiece D m hm
      (L.identityInvariantStablePieceIndex D m hm)) :=
  L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)
local instance descentPieceAffineHom : IsMonHom (L.descentPieceAffine D m hm) :=
  L.identityInvariantFinitePieceSourceMap_isMonHom D m hm _

/-- Every B coefficient has a selected-piece preimage. -/
theorem identityInvariantStablePiece_surjective :
    Function.Surjective (L.identityInvariantFinitePiece D m hm
      (L.identityInvariantStablePieceIndex D m hm)).val := by
  exact AffineKernelRelation.inclusion_surjective (k := κ)
    (B := L.identityRightInvariantRing D m hm)
    (C := L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm))
    (L.descentPieceAffine D m hm)
    (L.descentPiAffine D m hm)
    (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)).val
    (L.identityRightInvariantRing D m hm).val Subtype.val_injective
    (L.identityInvariantFinitePieceSourceMap_coordinates D m hm _)
    (L.identityRightInvariantProjection_coordinates D m hm)
    (L.identityInvariantFinitePieceCoordinates_faithfullyFlat D m hm _)
    (fun X p hp => (L.identityInvariantStablePiece_pointKernel D m hm X p).mp hp)

/-- The selected subalgebra equals all of same B. -/
theorem identityInvariantStablePiece_eq_top :
    L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm) = ⊤ := by
  apply top_unique
  intro b _
  obtain ⟨c,rfl⟩ := L.identityInvariantStablePiece_surjective D m hm b
  exact c.property

/-- Canonical equivalence whose forward hom is the same inclusion. -/
def identityInvariantStablePieceEquiv :
    L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm) ≃ₐ[κ]
      L.identityRightInvariantRing D m hm :=
  AlgEquiv.ofBijective _ ⟨Subtype.val_injective, L.identityInvariantStablePiece_surjective D m hm⟩
theorem identityInvariantStablePieceEquiv_val
    (c : L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)) :
    L.identityInvariantStablePieceEquiv D m hm c = c.val := rfl

/-- Global finite generation of the same invariant coordinate algebra. -/
theorem identityRightInvariantRing_finiteType :
    Algebra.FiniteType κ (L.identityRightInvariantRing D m hm) := by
  letI := L.identityInvariantFinitePiece_finiteType D m hm (L.identityInvariantStablePieceIndex D m hm)
  exact Algebra.FiniteType.of_surjective _ (L.identityInvariantStablePiece_surjective D m hm)

/-- The literal whole B inclusion is faithfully flat. -/
theorem identityRightInvariantCoordinates_faithfullyFlat :
    (L.identityRightInvariantRing D m hm).val.toRingHom.FaithfullyFlat := by
  exact FaithfulAffineEqualizer.of_bijective_intermediate
    (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)).val
    (L.identityRightInvariantRing D m hm).val
    ⟨Subtype.val_injective, L.identityInvariantStablePiece_surjective D m hm⟩
    (L.identityInvariantFinitePieceCoordinates_faithfullyFlat D m hm _)

/-- Same pi is Flat and scheme-surjective. -/
theorem identityRightInvariantProjection_flat_surjective :
    Flat (L.identityRightInvariantProjection D m hm).left ∧
      Surjective (L.identityRightInvariantProjection D m hm).left := by
  have hπ : NaiveOrthogonal.affineOverHomEquiv (L.identityRightInvariantRing D m hm)
      (L.identityKernelObject D m) (L.descentPiAffine D m hm) =
      (L.identityRightInvariantRing D m hm).val := by
    exact L.identityRightInvariantProjection_coordinates D m hm
  apply FaithfulAffineEqualizer.flat_surjective_of_faithfullyFlat (L.descentPiAffine D m hm)
  rw [hπ]
  exact L.identityRightInvariantCoordinates_faithfullyFlat D m hm


/-- Faithful flatness of the entire scheme projection. -/
theorem identityRightInvariantProjection_faithfullyFlat :
    (L.identityRightInvariantProjection D m hm).left.appTop.hom.FaithfullyFlat := by
  letI := (L.identityRightInvariantProjection_flat_surjective D m hm).2
  exact (AffineFieldFlat.faithfullyFlat_iff_flat _).mpr
    (L.identityRightInvariantProjection_flat_surjective D m hm).1

/-- Same Spec(B) is affine and finite type over the residue field. -/
theorem identityRightInvariantObject_geometry :
    IsAffine (L.identityRightInvariantObject D m hm).left ∧
      LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := by
  exact FaithfulAffineEqualizer.geometry κ (L.identityRightInvariantRing D m hm)
    (L.identityRightInvariantRing_finiteType D m hm)

/-- Same scheme projection to the selected piece is an isomorphism. -/
def identityInvariantStablePieceSchemeIso :
    L.identityRightInvariantObject D m hm ≅
      L.identityInvariantFinitePieceObject D m hm (L.identityInvariantStablePieceIndex D m hm) :=
  ComponentAffine.algebraIso (L.identityInvariantStablePieceEquiv D m hm)

theorem identityInvariantStablePieceSchemeIso_hom :
    (L.identityInvariantStablePieceSchemeIso D m hm).hom =
      L.identityInvariantFinitePieceProjection D m hm (L.identityInvariantStablePieceIndex D m hm) := rfl

theorem identityInvariantStablePieceSchemeIso_isMonHom :
    IsMonHom (L.identityInvariantStablePieceSchemeIso D m hm).hom :=
  L.identityInvariantFinitePieceProjection_isMonHom D m hm _

theorem identityInvariantStablePieceSchemeIso_inv_isMonHom :
    IsMonHom (L.identityInvariantStablePieceSchemeIso D m hm).inv := by
  letI := L.identityInvariantStablePieceSchemeIso_isMonHom D m hm
  exact CategoryTheory.instIsMonHomInvOfHom _

theorem identityInvariantStablePieceSchemeIso_source :
    L.identityRightInvariantProjection D m hm ≫
      (L.identityInvariantStablePieceSchemeIso D m hm).hom =
      L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm) := rfl

/-- Reduced finite-type invariant group over finite kappa is Smooth. -/
theorem identityRightInvariantObject_smooth :
    Smooth (L.identityRightInvariantObject D m hm).hom := by
  exact FaithfulAffineEqualizer.smooth κ (L.identityRightInvariantRing D m hm)
    (L.identityRightInvariantRing_finiteType D m hm)
    (L.identityRightInvariantRing_reduced D m hm)

/-- Same pi is finitely presented; together with proved FF this gives its
flat finite-presentation geometry before any kernel-U0 equality. -/
theorem identityRightInvariantProjection_finitePresentation :
    LocallyOfFinitePresentation (L.identityRightInvariantProjection D m hm).left := by
  letI := L.identityKernelProjection_smooth D m hm
  letI := (L.identityRightInvariantObject_geometry D m hm).2
  exact AffineGroupFlatNeighborhood.map_finitePresentation _

variable (K : Type u) [Field K] [Algebra κ K]
local instance descentRightB : Algebra K (L.identityRightInvariantRing D m hm ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance descentRightG0 : Algebra K (NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra

/-- Every-field extension of the entire coefficient inclusion. -/
def identityRightInvariantFieldCoordinates :
    L.identityRightInvariantRing D m hm ⊗[κ] K →ₐ[K]
      NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K :=
  ComponentAffineField.coordinateMap K (L.identityRightInvariantRing D m hm).val

theorem identityRightInvariantFieldCoordinates_tmul
    (b : L.identityRightInvariantRing D m hm) (a : K) :
    L.identityRightInvariantFieldCoordinates D m hm K (b ⊗ₜ[κ] a) = b.val ⊗ₜ[κ] a := rfl

/-- Both field projections and the entire square agree. -/
theorem identityRightInvariantFieldCoordinates_square :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.identityRightInvariantProjection D m hm) ≫
      (GroupFiberNeighborhood.tensorOverIso (A := κ) (L.identityRightInvariantRing D m hm) K).hom =
      (AffineFieldFlat.fieldIso K (L.identityKernelObject D m)).hom ≫
        AffineEtaleReduction.affineMap (L.identityRightInvariantFieldCoordinates D m hm K) := by
  have h := InjectiveFieldCoordinates.field_square (k := κ)
    (B := L.identityRightInvariantRing D m hm) (L.descentPiAffine D m hm) K
  have hπ : NaiveOrthogonal.affineOverHomEquiv (L.identityRightInvariantRing D m hm)
      (L.identityKernelObject D m) (L.descentPiAffine D m hm) =
      (L.identityRightInvariantRing D m hm).val := by
    exact L.identityRightInvariantProjection_coordinates D m hm
  rw [hπ] at h
  exact h

theorem identityRightInvariantFieldCoordinates_faithfullyFlat :
    (L.identityRightInvariantFieldCoordinates D m hm K).toRingHom.FaithfullyFlat :=
  FaithfulAffineEqualizer.field_faithfullyFlat _
    (L.identityRightInvariantCoordinates_faithfullyFlat D m hm) K

/-- Every field pullback of same pi is Flat and surjective. -/
theorem identityRightInvariantFieldProjection_flat_surjective :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantProjection D m hm)).left ∧
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityRightInvariantProjection D m hm)).left :=
  ⟨MorphismProperty.overPullbackMap (P := @Flat) _ _
      (L.identityRightInvariantProjection_flat_surjective D m hm).1,
    MorphismProperty.overPullbackMap (P := @Surjective) _ _
      (L.identityRightInvariantProjection_flat_surjective D m hm).2⟩
end LocalDensityMass.BasedLattice
