import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.InjectiveFieldCoordinates
import LocalDensityMass.Foundations.FlatDescent.DenseGroupFlatness
import LocalDensityMass.Geometry.Kernel.Quotients.KernelInvariantFibreStabilization

/-! Finite Hopf piece maps are faithfully flat, over the base field and every receiving field. Reduced geometry, localized flat
opens, dense translated covers and whole coordinates are retained.
This does not identify B with a piece or the whole pi kernel with U⁰. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory Topology
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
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
local instance pieceFlatBAddZero : AddZeroClass (L.identityRightInvariantRing D m hm) :=
  @AddMonoid.toAddZeroClass _ (@AddCommMonoid.toAddMonoid _ (L.invariantDeltaAddCommMonoid D m hm))
local instance pieceFlatG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance pieceFlatG0Affine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
include hm in
def pieceFlatG0Smooth : Smooth (L.identityKernelObject D m).hom :=
  L.identityKernelProjection_smooth D m hm

/-- Smoothness gives reducedness of the same entire invariant B. -/
theorem identityRightInvariantRing_reduced : _root_.IsReduced (L.identityRightInvariantRing D m hm) := by
  letI := L.pieceFlatG0Smooth D m hm
  letI := AffineReducedField.global_smooth (L.identityKernelObject D m)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) := SmoothFieldReduced.reduced (K := κ)
  exact isReduced_of_injective (L.identityRightInvariantRing D m hm).val Subtype.val_injective

variable (s : Finset (L.identityRightInvariantRing D m hm))
def pieceFlatCPow : Pow (L.identityInvariantFinitePiece D m hm s) ℕ := inferInstance
local instance pieceFlatCAddZero : AddZeroClass (L.identityInvariantFinitePiece D m hm s) :=
  @AddMonoid.toAddZeroClass _ (@AddCommMonoid.toAddMonoid _ (L.finitePieceAddCommMonoid D m hm s))
local instance pieceFlatOwnGroup : GrpObj (L.identityInvariantFinitePieceObject D m hm s) :=
  L.identityInvariantFinitePieceGroup D m hm s
local instance pieceFlatOwnAffine : IsAffine (L.identityInvariantFinitePieceObject D m hm s).left :=
  (L.identityInvariantFinitePiece_geometry D m hm s).1
local instance pieceFlatOwnFT : LocallyOfFiniteType (L.identityInvariantFinitePieceObject D m hm s).hom :=
  (L.identityInvariantFinitePiece_geometry D m hm s).2

/-- Coefficient injection proves reducedness of every finite piece. -/
theorem identityInvariantFinitePiece_reduced :
    _root_.IsReduced (L.identityInvariantFinitePiece D m hm s) := by
  letI := L.identityRightInvariantRing_reduced D m hm
  exact isReduced_of_injective (L.identityInvariantFinitePiece D m hm s).val Subtype.val_injective
local instance pieceFlatOwnReduced : IsReduced (L.identityInvariantFinitePieceObject D m hm s).left := by
  letI := L.identityInvariantFinitePiece_reduced D m hm s
  exact inferInstanceAs (IsReduced (Spec _))

/-- Finite-field reduced group geometry gives residue field Smoothness. -/
theorem identityInvariantFinitePiece_smooth :
    Smooth (L.identityInvariantFinitePieceObject D m hm s).hom :=
  FiniteFieldReducedGroupSmooth.smooth _

/-- Entire source-map image is dense, with no surjectivity certificate. -/
theorem identityInvariantFinitePieceSourceMap_dense :
    DenseRange (L.identityInvariantFinitePieceSourceMap D m hm s).left := by
  apply InjectiveFieldCoordinates.lattice_dense
    (B := L.identityInvariantFinitePiece D m hm s)
  rw [identityInvariantFinitePieceSourceMap_coordinates]
  exact L.identityInvariantFinitePieceSourceMap_coordinates_injective D m hm s

/-- The map owns a nonempty flat target open. -/
theorem identityInvariantFinitePieceSourceMap_flatOpen :
    ∃ V : (L.identityInvariantFinitePieceObject D m hm s).left.Opens,
      (V : Set (L.identityInvariantFinitePieceObject D m hm s).left).Nonempty ∧
      Flat (pullback.fst V.ι (L.identityInvariantFinitePieceSourceMap D m hm s).left) :=
  by
    letI := L.pieceFlatG0Smooth D m hm
    exact AffineGroupFlatNeighborhood.nonempty_flat_open _

variable (K : Type u) [Field K] [Algebra κ K]
local instance pieceFlatRightC : Algebra K (L.identityInvariantFinitePiece D m hm s ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance pieceFlatRightG0 : Algebra K (NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K) :=
  Algebra.TensorProduct.rightAlgebra

/-- Scalar extension of the same C_s -> B -> Gamma(Gtilde0) inclusion. -/
def identityInvariantFinitePieceFieldCoordinates :
    L.identityInvariantFinitePiece D m hm s ⊗[κ] K →ₐ[K]
      NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K :=
  ComponentAffineField.coordinateMap K ((L.identityRightInvariantRing D m hm).val.comp
    (L.identityInvariantFinitePiece D m hm s).val)
theorem identityInvariantFinitePieceFieldCoordinates_tmul
    (c : L.identityInvariantFinitePiece D m hm s) (a : K) :
    L.identityInvariantFinitePieceFieldCoordinates D m hm s K (c ⊗ₜ[κ] a) = c.val.val ⊗ₜ[κ] a := rfl

theorem identityInvariantFinitePieceFieldCoordinates_injective :
    Function.Injective (L.identityInvariantFinitePieceFieldCoordinates D m hm s K) :=
  InjectiveFieldCoordinates.field_injective _
    (L.identityInvariantFinitePieceSourceMap_coordinates_injective D m hm s) K

/-- Entire field coordinates agree with the source and target
pullbacks, retaining both scalar projections. -/
theorem identityInvariantFinitePieceFieldCoordinates_square :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s) ≫
        (GroupFiberNeighborhood.tensorOverIso (A := κ) (L.identityInvariantFinitePiece D m hm s) K).hom =
      (AffineFieldFlat.fieldIso K (L.identityKernelObject D m)).hom ≫
        AffineEtaleReduction.affineMap (L.identityInvariantFinitePieceFieldCoordinates D m hm s K) := by
  have h := InjectiveFieldCoordinates.field_square
    (B := L.identityInvariantFinitePiece D m hm s)
    (L.identityInvariantFinitePieceSourceMap D m hm s) K
  rw [identityInvariantFinitePieceSourceMap_coordinates] at h
  exact h

/-- Affine finite-type geometry after every field extension. -/
theorem identityInvariantFinitePieceField_geometry :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    IsAffine (T.obj (L.identityInvariantFinitePieceObject D m hm s)).left ∧
      LocallyOfFiniteType (T.obj (L.identityInvariantFinitePieceObject D m hm s)).hom := by
  let e := AffineFieldFlat.fieldIso K (L.identityInvariantFinitePieceObject D m hm s)
  letI : Algebra K (NaiveOrthogonal.globalRing (L.identityInvariantFinitePieceObject D m hm s) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsAffine ((Over.forget _).obj (AffineEtaleReduction.affine (A := K)
      (NaiveOrthogonal.globalRing (L.identityInvariantFinitePieceObject D m hm s) ⊗[κ] K))) :=
    inferInstanceAs (IsAffine (Spec _))
  exact ⟨IsAffine.of_isIso ((Over.forget _).mapIso e).hom,
    by
      change LocallyOfFiniteType (pullback.snd _ _)
      infer_instance⟩

theorem identityInvariantFinitePieceField_reduced :
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)).left :=
  AffineReducedField.field_reduced _ K

theorem identityInvariantFinitePieceField_smooth :
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)).hom :=
  by
    letI := L.identityInvariantFinitePiece_smooth D m hm s
    change Smooth (pullback.snd _ _)
    infer_instance

theorem identityInvariantFinitePieceFieldSourceMap_dense :
    DenseRange ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left := by
  apply InjectiveFieldCoordinates.field_source_dense
    (B := L.identityInvariantFinitePiece D m hm s)
  rw [identityInvariantFinitePieceSourceMap_coordinates]
  exact L.identityInvariantFinitePieceSourceMap_coordinates_injective D m hm s

local instance pieceFlatFieldGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)) := Functor.grpObjObj
local instance pieceFlatFieldAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)).left :=
  (L.identityInvariantFinitePieceField_geometry D m hm s K).1
local instance pieceFlatFieldFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)).hom :=
  (L.identityInvariantFinitePieceField_geometry D m hm s K).2
local instance pieceFlatFieldReduced : IsReduced
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityInvariantFinitePieceObject D m hm s)).left :=
  L.identityInvariantFinitePieceField_reduced D m hm s K
include hm in
def pieceFlatFieldSourceSmooth : Smooth
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)).hom :=
  by
    letI := L.pieceFlatG0Smooth D m hm
    change Smooth (pullback.snd _ _)
    infer_instance
local instance pieceFlatFieldSourceAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)).left := by
  letI : Algebra K (NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsAffine ((Over.forget _).obj (AffineEtaleReduction.affine (A := K)
      (NaiveOrthogonal.globalRing (L.identityKernelObject D m) ⊗[κ] K))) :=
    inferInstanceAs (IsAffine (Spec _))
  exact IsAffine.of_isIso ((Over.forget _).mapIso (AffineFieldFlat.fieldIso K (L.identityKernelObject D m))).hom

/-- The whole scalar image is constructible; density is not a surjectivity claim. -/
theorem identityInvariantFinitePieceFieldSourceMap_constructible :
    IsConstructible (Set.range ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left) :=
  by
    letI := L.pieceFlatFieldSourceSmooth D m hm K
    exact AffineGroupFlatNeighborhood.image_constructible _

/-- Nonempty flat open after every field extension, including the
closure needed by translation propagation. The entire preimage is retained. -/
theorem identityInvariantFinitePieceFieldSourceMap_flatOpen :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    ∃ V : (T.obj (L.identityInvariantFinitePieceObject D m hm s)).left.Opens,
      (V : Set (T.obj (L.identityInvariantFinitePieceObject D m hm s)).left).Nonempty ∧
      Flat (pullback.fst V.ι (T.map (L.identityInvariantFinitePieceSourceMap D m hm s)).left) :=
  by
    letI := L.pieceFlatFieldSourceSmooth D m hm K
    exact AffineGroupFlatNeighborhood.nonempty_flat_open _

local instance pieceFlatSourceHom : IsMonHom (L.identityInvariantFinitePieceSourceMap D m hm s) :=
  L.identityInvariantFinitePieceSourceMap_isMonHom D m hm s
local instance pieceFlatFieldSourceGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityKernelObject D m)) :=
  Functor.grpObjObj
local instance pieceFlatFieldSourceHom : IsMonHom
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)) := Functor.map.instIsMonHom _ _ _

/-- Geometric density and the flat open prove whole flatness after every closed-field extension. No point-lift premise. -/
theorem identityInvariantFinitePieceFieldSourceMap_closed_flat [IsAlgClosed K] :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left := by
  letI := L.pieceFlatFieldSourceSmooth D m hm K
  exact DenseGroupFlatness.flat _ (L.identityInvariantFinitePieceFieldSourceMap_dense D m hm s K)

/-- Faithful field-tensor reflection gives same map Flat, for every
piece, including the selected kernel-stabilizing piece. -/
theorem identityInvariantFinitePieceSourceMap_flat :
    Flat (L.identityInvariantFinitePieceSourceMap D m hm s).left := by
  let f := L.identityInvariantFinitePieceSourceMap D m hm s
  let K := AlgebraicClosure κ
  exact (AffineFieldFlat.scalar_flat_iff f K).mp
    ((AffineFieldFlat.field_flat_iff_coordinate f K).mp
      (L.identityInvariantFinitePieceFieldSourceMap_closed_flat D m hm s K))

/-- The whole geometric map is surjective by its open image and the
proved dense translation cover, not by point-density substitution. -/
theorem identityInvariantFinitePieceFieldSourceMap_closed_surjective [IsAlgClosed K] :
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left := by
  letI := L.pieceFlatFieldSourceSmooth D m hm K
  exact DenseGroupFlatness.surjective _ (L.identityInvariantFinitePieceFieldSourceMap_dense D m hm s K)

/-- Cartesian field projections reflect source-map scheme surjectivity. -/
theorem identityInvariantFinitePieceSourceMap_surjective :
    Surjective (L.identityInvariantFinitePieceSourceMap D m hm s).left :=
  FieldPullbackSurjectivity.reflects _ (AlgebraicClosure κ)
    (L.identityInvariantFinitePieceFieldSourceMap_closed_surjective D m hm s (AlgebraicClosure κ))

/-- Same entire group map is faithfully flat. -/
theorem identityInvariantFinitePieceSourceMap_faithfullyFlat :
    (L.identityInvariantFinitePieceSourceMap D m hm s).left.appTop.hom.FaithfullyFlat := by
  letI := L.identityInvariantFinitePieceSourceMap_surjective D m hm s
  exact (AffineFieldFlat.faithfullyFlat_iff_flat _).mpr
    (L.identityInvariantFinitePieceSourceMap_flat D m hm s)

/-- All coefficients, literally C_s -> B -> Gamma(Gtilde0), form a
faithfully flat algebra map. No Gamma or scalar comparison is discarded. -/
theorem identityInvariantFinitePieceCoordinates_faithfullyFlat :
    ((L.identityRightInvariantRing D m hm).val.comp
      (L.identityInvariantFinitePiece D m hm s).val).toRingHom.FaithfullyFlat := by
  have h := InjectiveFieldCoordinates.faithfullyFlat
    (B := L.identityInvariantFinitePiece D m hm s)
    (L.identityInvariantFinitePieceSourceMap D m hm s)
    (L.identityInvariantFinitePieceSourceMap_flat D m hm s)
    (L.identityInvariantFinitePieceSourceMap_surjective D m hm s)
  rw [identityInvariantFinitePieceSourceMap_coordinates] at h
  exact h

/-- Every field pullback of the same map is flat. -/
theorem identityInvariantFinitePieceFieldSourceMap_flat :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left :=
  MorphismProperty.overPullbackMap (P := @Flat) _ _ (L.identityInvariantFinitePieceSourceMap_flat D m hm s)

/-- Every field pullback is surjective, with no degree or closure condition. -/
theorem identityInvariantFinitePieceFieldSourceMap_surjective :
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityInvariantFinitePieceSourceMap D m hm s)).left :=
  MorphismProperty.overPullbackMap (P := @Surjective) _ _ (L.identityInvariantFinitePieceSourceMap_surjective D m hm s)

/-- The kernel-stabilizing piece has the faithful-flat map. -/
theorem identityInvariantStablePieceSourceMap_faithfullyFlat :
    (L.identityInvariantFinitePieceSourceMap D m hm
      (L.identityInvariantStablePieceIndex D m hm)).left.appTop.hom.FaithfullyFlat :=
  L.identityInvariantFinitePieceSourceMap_faithfullyFlat D m hm _

/-- Every receiving-field coordinate hom is faithfully flat, retaining
all c tensor a coefficients and both geometric projection squares. -/
theorem identityInvariantFinitePieceFieldCoordinates_faithfullyFlat :
    (L.identityInvariantFinitePieceFieldCoordinates D m hm s K).toRingHom.FaithfullyFlat := by
  let φ := (L.identityRightInvariantRing D m hm).val.comp
    (L.identityInvariantFinitePiece D m hm s).val
  obtain ⟨hF,hS⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.toRingHom)).mpr
    (L.identityInvariantFinitePieceCoordinates_faithfullyFlat D m hm s)
  letI : Flat (AffineEtaleReduction.affineMap φ).left := hF
  letI : Surjective (AffineEtaleReduction.affineMap φ).left := hS
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (ComponentAffineField.coordinateMap K φ).toRingHom)).mp
    ⟨ComponentAffineField.coordinateMap_flat K φ, ComponentAffineField.coordinateMap_surjective K φ⟩
end LocalDensityMass.BasedLattice
