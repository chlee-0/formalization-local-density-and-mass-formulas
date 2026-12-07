import LocalDensityMass.Geometry.Smoothening.AffineFiniteHopfPieceGroup
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantKernelReduction

/-! Finitely generated Hopf pieces inside same residue field invariant B.
Every finite family is covered; same delta/S/epsilon and projection
are retained. This is not finite generation of the entire B or a quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance finitePieceAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityRightInvariantRing D m hm)) :=
  L.identityRightInvariantGroup D m hm
local instance finitePieceGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance finitePieceG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m

/-- Extracted coproduct is the same retained delta. -/
theorem identityRightInvariantExtractedDelta :
    AffineEtaleReduction.comultiplication (A := κ) (L.identityRightInvariantRing D m hm) =
      L.identityRightInvariantComultiplication D m hm := by
  apply (AffineEtaleReduction.coordinatesEquiv (L.identityRightInvariantRing D m hm)).symm.injective
  change AffineEtaleReduction.affineMap _ = AffineEtaleReduction.affineMap _
  exact (ComponentAffine.extracted_comultiplication).symm.trans
    (L.identityRightInvariantGroup_multiplication_tensor D m hm)

/-- Extracted counit is the same retained epsilon. -/
theorem identityRightInvariantExtractedCounit :
    AffineEtaleReduction.counit (A := κ) (L.identityRightInvariantRing D m hm) =
      L.identityRightInvariantUnitAlgebra D m hm := by
  have h := (ComponentAffine.extracted_counit (k := κ) (B := L.identityRightInvariantRing D m hm)).symm.trans
    ((L.identityRightInvariantGroup_unit D m hm).trans
      (congrArg (fun f => f.left) (L.identityRightInvariantUnitAlgebra_scheme D m hm).symm))
  have he := Spec.map_injective h
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (L.identityRightInvariantRing D m hm) ⟶ CommRingCat.of κ => f x) he

/-- Extracted inverse is the same retained S. -/
theorem identityRightInvariantExtractedInverse :
    AffineEtaleReduction.coinverse (A := κ) (L.identityRightInvariantRing D m hm) =
      L.identityRightInvariantInverseAlgebra D m hm := by
  have h := (ComponentAffine.extracted_coinverse (k := κ) (B := L.identityRightInvariantRing D m hm)).symm.trans
    (congrArg (fun f => f.left) (L.identityRightInvariantGroup_inverse D m hm))
  have he := Spec.map_injective h
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (L.identityRightInvariantRing D m hm) ⟶
    CommRingCat.of (L.identityRightInvariantRing D m hm) => f x) he

variable (s : Finset (L.identityRightInvariantRing D m hm))
/-- Finite generated subalgebra of same B, from the coaction coefficients. -/
def identityInvariantFinitePiece : Subalgebra κ (L.identityRightInvariantRing D m hm) :=
  AffineFiniteHopfPiece.algebra _ s
local instance finitePieceRing : CommRing (L.identityInvariantFinitePiece D m hm s) :=
  Subalgebra.toCommRing _
local instance finitePieceAlgebra : Algebra κ (L.identityInvariantFinitePiece D m hm s) :=
  Subalgebra.algebra _
local instance finitePieceAddCommMonoid : AddCommMonoid (L.identityInvariantFinitePiece D m hm s) :=
  @AddCommGroup.toAddCommMonoid _ (@Ring.toAddCommGroup _
    (@CommRing.toRing _ (L.finitePieceRing D m hm s)))
local instance finitePieceModule : Module κ (L.identityInvariantFinitePiece D m hm s) :=
  @Algebra.toModule κ _ inferInstance _ (L.finitePieceAlgebra D m hm s)
theorem identityInvariantFinitePiece_finiteType :
    Algebra.FiniteType κ (L.identityInvariantFinitePiece D m hm s) :=
  AffineFiniteHopfPiece.finiteType _ s
theorem identityInvariantFinitePiece_contains (b : L.identityRightInvariantRing D m hm) (hb : b ∈ s) :
    b ∈ L.identityInvariantFinitePiece D m hm s := AffineFiniteHopfPiece.mem_algebra_of_mem_seed _ s b hb
def identityInvariantFinitePieceDelta :
    L.identityInvariantFinitePiece D m hm s →ₐ[κ]
      L.identityInvariantFinitePiece D m hm s ⊗[κ] L.identityInvariantFinitePiece D m hm s :=
  AffineFiniteHopfPiece.delta _ s
def identityInvariantFinitePieceInverse : L.identityInvariantFinitePiece D m hm s →ₐ[κ]
    L.identityInvariantFinitePiece D m hm s := AffineFiniteHopfPiece.inverse _ s
def identityInvariantFinitePieceCounit : L.identityInvariantFinitePiece D m hm s →ₐ[κ] κ :=
  AffineFiniteHopfPiece.epsilon _ s

theorem identityInvariantFinitePieceDelta_coordinates :
    (Algebra.TensorProduct.map (L.identityInvariantFinitePiece D m hm s).val
      (L.identityInvariantFinitePiece D m hm s).val).comp (L.identityInvariantFinitePieceDelta D m hm s) =
      (L.identityRightInvariantComultiplication D m hm).comp (L.identityInvariantFinitePiece D m hm s).val := by
  exact (AffineFiniteHopfPiece.delta_coordinates _ s).trans
    (congrArg (fun f => f.comp (L.identityInvariantFinitePiece D m hm s).val)
      (L.identityRightInvariantExtractedDelta D m hm))
theorem identityInvariantFinitePieceInverse_coordinates :
    (L.identityInvariantFinitePiece D m hm s).val.comp (L.identityInvariantFinitePieceInverse D m hm s) =
      (L.identityRightInvariantInverseAlgebra D m hm).comp (L.identityInvariantFinitePiece D m hm s).val := by
  exact (AffineFiniteHopfPiece.inverse_coordinates _ s).trans
    (congrArg (fun f => f.comp (L.identityInvariantFinitePiece D m hm s).val)
      (L.identityRightInvariantExtractedInverse D m hm))
theorem identityInvariantFinitePieceCounit_coordinates :
    L.identityInvariantFinitePieceCounit D m hm s =
      (L.identityRightInvariantUnitAlgebra D m hm).comp (L.identityInvariantFinitePiece D m hm s).val :=
  congrArg (fun f => f.comp (L.identityInvariantFinitePiece D m hm s).val)
    (L.identityRightInvariantExtractedCounit D m hm)

def identityInvariantFinitePieceObject :=
  AffineEtaleReduction.affine (A := κ) (L.identityInvariantFinitePiece D m hm s)
def identityInvariantFinitePieceGroup : GrpObj (L.identityInvariantFinitePieceObject D m hm s) :=
  AffineFiniteHopfPiece.group _ s
def identityInvariantFinitePieceProjection : L.identityRightInvariantObject D m hm ⟶
    L.identityInvariantFinitePieceObject D m hm s :=
  AffineEtaleReduction.affineMap (L.identityInvariantFinitePiece D m hm s).val
theorem identityInvariantFinitePiece_geometry :
    IsAffine (L.identityInvariantFinitePieceObject D m hm s).left ∧
      LocallyOfFiniteType (L.identityInvariantFinitePieceObject D m hm s).hom :=
  AffineFiniteHopfPiece.geometry _ s
theorem identityInvariantFinitePieceProjection_isMonHom :
    letI := L.identityInvariantFinitePieceGroup D m hm s
    IsMonHom (L.identityInvariantFinitePieceProjection D m hm s) :=
  AffineFiniteHopfPiece.projection_isMonHom (k := κ) _ s

/-- Projection through this finite group piece. -/
def identityInvariantFinitePieceSourceMap : L.identityKernelObject D m ⟶
    L.identityInvariantFinitePieceObject D m hm s :=
  L.identityRightInvariantProjection D m hm ≫ L.identityInvariantFinitePieceProjection D m hm s
theorem identityInvariantFinitePieceSourceMap_isMonHom :
    letI := L.identityInvariantFinitePieceGroup D m hm s
    IsMonHom (L.identityInvariantFinitePieceSourceMap D m hm s) := by
  letI := L.identityInvariantFinitePieceGroup D m hm s
  letI := L.identityInvariantFinitePieceProjection_isMonHom D m hm s
  letI := L.identityRightInvariantProjection_isMonHom D m hm
  exact CategoryTheory.instIsMonHomComp _ _
theorem identityInvariantFinitePieceSourceMap_triangle :
    L.identityRightInvariantProjection D m hm ≫ L.identityInvariantFinitePieceProjection D m hm s =
      L.identityInvariantFinitePieceSourceMap D m hm s := rfl

/-- Whole coordinates are the composite of both subtype inclusions. -/
theorem identityInvariantFinitePieceSourceMap_coordinates :
    NaiveOrthogonal.affineOverHomEquiv (L.identityInvariantFinitePiece D m hm s)
      (L.identityKernelObject D m) (L.identityInvariantFinitePieceSourceMap D m hm s) =
      (L.identityRightInvariantRing D m hm).val.comp (L.identityInvariantFinitePiece D m hm s).val := by
  change NaiveOrthogonal.affineOverHomEquiv _ _
    (L.identityRightInvariantProjection D m hm ≫
      AffineEtaleReduction.affineMap (L.identityInvariantFinitePiece D m hm s).val) = _
  exact (@ComponentAffine.coordinates_spec_comp κ inferInstance (L.identityInvariantFinitePiece D m hm s)
    (L.identityRightInvariantRing D m hm)
    (L.finitePieceRing D m hm s) (L.finitePieceAlgebra D m hm s) (L.invariantDeltaRing D m hm)
    (L.invariantDeltaAlgebra D m hm) (L.identityKernelObject D m)
    (L.identityRightInvariantProjection D m hm) (L.identityInvariantFinitePiece D m hm s).val).trans
    (congrArg (fun f : L.identityRightInvariantRing D m hm →ₐ[κ]
      NaiveOrthogonal.globalRing (L.identityKernelObject D m) =>
        f.comp (L.identityInvariantFinitePiece D m hm s).val)
      (L.identityRightInvariantProjection_coordinates D m hm))

/-- The source coefficient map to every finite piece is injective. -/
theorem identityInvariantFinitePieceSourceMap_coordinates_injective :
    Function.Injective ((L.identityRightInvariantRing D m hm).val.comp
      (L.identityInvariantFinitePiece D m hm s).val) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact h

theorem identityInvariantFinitePieces_directed (t : Finset (L.identityRightInvariantRing D m hm)) :
    ∃ u : Finset (L.identityRightInvariantRing D m hm),
      L.identityInvariantFinitePiece D m hm s ≤ L.identityInvariantFinitePiece D m hm u ∧
      L.identityInvariantFinitePiece D m hm t ≤ L.identityInvariantFinitePiece D m hm u :=
  AffineFiniteHopfPiece.directed _ s t

theorem identityInvariantFinitePieces_cover (b : L.identityRightInvariantRing D m hm) :
    ∃ s : Finset (L.identityRightInvariantRing D m hm), b ∈ L.identityInvariantFinitePiece D m hm s :=
  AffineFiniteHopfPiece.covers _ b

end LocalDensityMass.BasedLattice
