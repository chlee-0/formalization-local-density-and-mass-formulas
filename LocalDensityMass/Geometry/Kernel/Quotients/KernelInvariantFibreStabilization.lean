import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineAugmentationKernel
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantFinitePieces
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantKernel

/-! Entire invariant projection fibre ideal and its finite Hopf
piece stabilization. This is ideal/kernel stabilization, not finite
generation of B, faithful flatness or identification of the kernel with U⁰. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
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
local instance fibreG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance fibreBGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm)) :=
  L.identityRightInvariantGroup D m hm
local instance fibreBNominalGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance fibreG0Affine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance fibrePiHom : IsMonHom (L.identityRightInvariantProjection D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm

private abbrev fibrePiAffine : L.identityKernelObject D m ⟶
    AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm) :=
  L.identityRightInvariantProjection D m hm
local instance fibrePiAffineHom : IsMonHom (L.fibrePiAffine D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm

/-- Entire augmentation ideal in the same source Gamma ring. -/
def identityRightInvariantFibreIdeal : Ideal (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) :=
  AugmentationFibre.ideal (L.identityRightInvariantRing D m hm).val
    (L.identityRightInvariantUnitAlgebra D m hm)

include hm in
/-- The source, rather than the unproved finite-type B, is noetherian. -/
theorem identityInvariantSource_noetherian :
    IsNoetherianRing (NaiveOrthogonal.globalRing (L.identityKernelObject D m)) := by
  letI := L.identityKernelProjection_smooth D m hm
  letI := ComponentAffine.globalFiniteType (L.identityKernelObject D m)
  exact Algebra.FiniteType.isNoetherianRing κ _

/-- The ideal of the unit pullback is the same full coefficient ideal. -/
theorem identityRightInvariantKernel_coordinateIdeal :
    AffineAugmentationKernel.ideal (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm) =
      L.identityRightInvariantFibreIdeal D m hm := by
  unfold AffineAugmentationKernel.ideal AffineAugmentationKernel.coordinates identityRightInvariantFibreIdeal
  apply congrArg₂ AugmentationFibre.ideal
  · exact L.identityRightInvariantProjection_coordinates D m hm
  · exact L.identityRightInvariantExtractedCounit D m hm


/-- Quotient Spec of the entire fibre ideal, with no receiving geometry premise. -/
def identityInvariantFibreQuotientObject :=
  AffineAugmentationKernel.object (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm)
def identityInvariantFibreQuotientInclusion :
    L.identityInvariantFibreQuotientObject D m hm ⟶ L.identityKernelObject D m :=
  AffineAugmentationKernel.inclusion (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm)

/-- This quotient is the whole prior pi kernel, not a reduced replacement. -/
def identityInvariantFibreQuotientIso : L.identityInvariantFibreQuotientObject D m hm ≅
    L.identityRightInvariantKernelObject D m hm :=
  AffineAugmentationKernel.kernelIso (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm)
theorem identityInvariantFibreQuotientIso_triangle :
    (L.identityInvariantFibreQuotientIso D m hm).hom ≫
      L.identityRightInvariantKernelInclusion D m hm =
      L.identityInvariantFibreQuotientInclusion D m hm :=
  AffineAugmentationKernel.toKernel_triangle (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm)
theorem identityInvariantFibreQuotientIso_base :
    (L.identityInvariantFibreQuotientIso D m hm).hom ≫
      GroupSchemeKernel.baseProjection (L.fibrePiAffine D m hm) =
      CartesianMonoidalCategory.toUnit (L.identityInvariantFibreQuotientObject D m hm) :=
  AffineAugmentationKernel.kernelIso_base (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm)

/-- Finite selection inside same B stabilizes the entire ideal at a constructed Hopf piece. No stabilization or finite-generation certificate. -/
theorem identityInvariantFibre_stabilizes :
    ∃ s : Finset (L.identityRightInvariantRing D m hm),
      AugmentationFibre.ideal
        ((L.identityRightInvariantRing D m hm).val.comp (L.identityInvariantFinitePiece D m hm s).val)
        ((L.identityRightInvariantUnitAlgebra D m hm).comp (L.identityInvariantFinitePiece D m hm s).val) =
      L.identityRightInvariantFibreIdeal D m hm := by
  letI := L.identityInvariantSource_noetherian D m hm
  obtain ⟨s,_,hs⟩ := AugmentationFibre.finite_selection (L.identityRightInvariantRing D m hm).val
    (L.identityRightInvariantUnitAlgebra D m hm)
  exact ⟨s, hs _ (L.identityInvariantFinitePiece_contains D m hm s)⟩

/-- One index chosen from the PROVED ideal stabilization. -/
def identityInvariantStablePieceIndex : Finset (L.identityRightInvariantRing D m hm) :=
  Classical.choose (L.identityInvariantFibre_stabilizes D m hm)
theorem identityInvariantStablePiece_ideal :
    AugmentationFibre.ideal
      ((L.identityRightInvariantRing D m hm).val.comp
        (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)).val)
      ((L.identityRightInvariantUnitAlgebra D m hm).comp
        (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)).val) =
      L.identityRightInvariantFibreIdeal D m hm :=
  Classical.choose_spec (L.identityInvariantFibre_stabilizes D m hm)

local instance stablePieceGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm))) :=
  L.identityInvariantFinitePieceGroup D m hm _
local instance stablePieceNominalGroup : GrpObj
    (L.identityInvariantFinitePieceObject D m hm (L.identityInvariantStablePieceIndex D m hm)) :=
  L.identityInvariantFinitePieceGroup D m hm _
local instance stablePieceSourceHom : IsMonHom
    (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)) :=
  L.identityInvariantFinitePieceSourceMap_isMonHom D m hm _

/-- The finite-type group map has the same entire unit-fibre ideal. -/
theorem identityInvariantStablePiece_coordinateIdeal :
    AffineAugmentationKernel.ideal (k := κ)
      (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)) =
      AffineAugmentationKernel.ideal (k := κ) (B := L.identityRightInvariantRing D m hm) (L.fibrePiAffine D m hm) := by
  have hπ : AffineAugmentationKernel.coordinates (L.fibrePiAffine D m hm) =
      (L.identityRightInvariantRing D m hm).val := by
    exact L.identityRightInvariantProjection_coordinates D m hm
  unfold AffineAugmentationKernel.ideal
  rw [hπ]
  have hτ : AffineAugmentationKernel.coordinates
      (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)) =
      (L.identityRightInvariantRing D m hm).val.comp
        (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)).val := by
    exact L.identityInvariantFinitePieceSourceMap_coordinates D m hm _
  rw [hτ]
  have hc : AffineEtaleReduction.counit (A := κ)
      (L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)) =
      L.identityInvariantFinitePieceCounit D m hm (L.identityInvariantStablePieceIndex D m hm) :=
    AffineFiniteHopfPiece.extracted_counit
      (R := L.identityRightInvariantRing D m hm) (L.identityInvariantStablePieceIndex D m hm)
  rw [hc, identityInvariantFinitePieceCounit_coordinates, identityRightInvariantExtractedCounit]
  exact L.identityInvariantStablePiece_ideal D m hm

/-- Exact identity equations agree on every scheme test, including nonreduced ones. -/
theorem identityInvariantStablePiece_pointKernel
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityKernelObject D m) :
    p ≫ L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm) = 1 ↔
      p ≫ L.identityRightInvariantProjection D m hm = 1 := by
  let f := L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)
  let g := L.fibrePiAffine D m hm
  have h₁ := AffineAugmentationKernel.point_iff (k := κ)
    (B := L.identityInvariantFinitePiece D m hm (L.identityInvariantStablePieceIndex D m hm)) f X p
  have h₂ := AffineAugmentationKernel.point_iff (k := κ)
    (B := L.identityRightInvariantRing D m hm) g X p
  have he := L.identityInvariantStablePiece_coordinateIdeal D m hm
  change AffineAugmentationKernel.ideal f = AffineAugmentationKernel.ideal g at he
  rw [he] at h₁
  exact h₁.symm.trans h₂


/-- Unit fibre of the selected finite-type group map. -/
def identityInvariantStablePieceKernelObject := GroupSchemeKernel.object
  (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm))
def identityInvariantStablePieceKernelInclusion :
    L.identityInvariantStablePieceKernelObject D m hm ⟶ L.identityKernelObject D m :=
  GroupSchemeKernel.inclusion _
def identityInvariantStablePieceKernelGroup : GrpObj (L.identityInvariantStablePieceKernelObject D m hm) :=
  GroupSchemeKernel.groupObject _
local instance stableFibreGroup : GrpObj (L.identityInvariantStablePieceKernelObject D m hm) :=
  L.identityInvariantStablePieceKernelGroup D m hm
local instance originalFibreGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  L.identityRightInvariantKernelGroup D m hm
local instance originalFibreHom : IsMonHom (L.identityRightInvariantKernelInclusion D m hm) :=
  L.identityRightInvariantKernelInclusion_isMonHom D m hm
local instance stableFibreHom : IsMonHom (L.identityInvariantStablePieceKernelInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom _

/-- Whole fibre maps into the selected piece fibre. -/
def identityInvariantKernelToStablePiece : L.identityRightInvariantKernelObject D m hm ⟶
    L.identityInvariantStablePieceKernelObject D m hm :=
  GroupSchemeKernel.lift _ (L.identityRightInvariantKernelInclusion D m hm)
    ((L.identityInvariantStablePiece_pointKernel D m hm _ _).mpr
      (L.identityRightInvariantKernelInclusion_identity D m hm))
theorem identityInvariantKernelToStablePiece_triangle :
    L.identityInvariantKernelToStablePiece D m hm ≫
      L.identityInvariantStablePieceKernelInclusion D m hm = L.identityRightInvariantKernelInclusion D m hm :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem identityInvariantKernelToStablePiece_isMonHom :
    IsMonHom (L.identityInvariantKernelToStablePiece D m hm) :=
  GroupSchemeKernel.lift_isMonHom _ _ _

/-- Reverse lift uses the proved entire identity-equation equivalence. -/
def identityInvariantStablePieceToKernel : L.identityInvariantStablePieceKernelObject D m hm ⟶
    L.identityRightInvariantKernelObject D m hm :=
  GroupSchemeKernel.lift _ (L.identityInvariantStablePieceKernelInclusion D m hm)
    ((L.identityInvariantStablePiece_pointKernel D m hm _ _).mp (GroupSchemeKernel.inclusion_identity _))
theorem identityInvariantStablePieceToKernel_triangle :
    L.identityInvariantStablePieceToKernel D m hm ≫ L.identityRightInvariantKernelInclusion D m hm =
      L.identityInvariantStablePieceKernelInclusion D m hm :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem identityInvariantStablePieceToKernel_isMonHom :
    IsMonHom (L.identityInvariantStablePieceToKernel D m hm) :=
  GroupSchemeKernel.lift_isMonHom _ _ _

/-- Group isomorphism of the same whole unit fibres, not their reductions. -/
def identityInvariantStablePieceKernelIso : L.identityRightInvariantKernelObject D m hm ≅
    L.identityInvariantStablePieceKernelObject D m hm where
  hom := L.identityInvariantKernelToStablePiece D m hm
  inv := L.identityInvariantStablePieceToKernel D m hm
  hom_inv_id := by
    letI : Mono (L.identityRightInvariantKernelInclusion D m hm) :=
      GroupSchemeKernel.inclusion_mono (L.fibrePiAffine D m hm)
    apply (cancel_mono (L.identityRightInvariantKernelInclusion D m hm)).mp
    rw [Category.assoc, identityInvariantStablePieceToKernel_triangle,
      identityInvariantKernelToStablePiece_triangle, Category.id_comp]
  inv_hom_id := by
    letI : Mono (L.identityInvariantStablePieceKernelInclusion D m hm) :=
      GroupSchemeKernel.inclusion_mono
        (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm))
    apply (cancel_mono (L.identityInvariantStablePieceKernelInclusion D m hm)).mp
    rw [Category.assoc, identityInvariantKernelToStablePiece_triangle,
      identityInvariantStablePieceToKernel_triangle, Category.id_comp]

theorem identityInvariantStablePieceKernelIso_base :
    (L.identityInvariantStablePieceKernelIso D m hm).hom ≫ GroupSchemeKernel.baseProjection
      (L.identityInvariantFinitePieceSourceMap D m hm (L.identityInvariantStablePieceIndex D m hm)) =
      GroupSchemeKernel.baseProjection (L.fibrePiAffine D m hm) :=
  Subsingleton.elim _ _

end LocalDensityMass.BasedLattice
