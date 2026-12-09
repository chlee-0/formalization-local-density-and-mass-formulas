import LocalDensityMass.Manuscript.Section04.BinaryFamilySmoothness
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents
import LocalDensityMass.Geometry.WallForm.WallMinimumBlock

/-! Source lem3d for the same selected binary Wall factor. Every matrix,
residue congruence, lift and endpoint is constructed from data. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open Matrix NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) {g : NaiveOrthogonal.Point L.gram A}

abbrev WallMinimumData.BinaryRing (B : L.WallMinimumData π g) :=
  WallBinaryFamily.Ring (WallBinaryFamily.upperSkew B.E) B.E

/-- The interpolation point uses the same image Z and integral rows Y. -/
def WallMinimumData.binaryFamilyPoint (B : L.WallMinimumData π g) (hπ : π ≠ 0) :
    NaiveOrthogonal.Point L.gram (B.BinaryRing L π) :=
  WallBinaryFamily.point L.gram (π^B.scale) (L.integralWallBlockZ g B.W) B.Y
    (WallBinaryFamily.upperSkew B.E) B.E L.gram_symmetric
    (WallBinaryFamily.upperSkew_transpose B.E)
    (L.integralWallBlock_YZ π B.scale hπ g B.W B.E B.Y B.block B.rows) B.rows

omit [IsDiscreteValuationRing A] in
theorem WallMinimumData.binarySkew_unit (B : L.WallMinimumData π g) (hr : B.rank=2) :
    IsUnit (WallBinaryFamily.upperSkew B.E).det :=
  WallBinaryFamily.upperSkew_unit B.E hr (fun r s h => ((B.binary_shape hr).2 r s h).2)

def WallMinimumData.binaryZeroEvaluation (B : L.WallMinimumData π g) (hr : B.rank=2) :
    B.BinaryRing L π →ₐ[A] A :=
  WallBinaryFamily.zeroEvaluation _ _ (B.binarySkew_unit L π hr)

def WallMinimumData.binaryOneEvaluation (B : L.WallMinimumData π g) : B.BinaryRing L π →ₐ[A] A :=
  WallBinaryFamily.oneEvaluation _ _ B.unit

omit [IsDiscreteValuationRing A] in
theorem WallMinimumData.binaryFamily_zero (B : L.WallMinimumData π g) (hπ : π ≠ 0)
    (hr : B.rank=2) : Point.mapHom L.gram (B.binaryZeroEvaluation L π hr)
      (B.binaryFamilyPoint L π hπ)=1 :=
  WallBinaryFamily.point_zero _ _ _ _ _ _ _ _ _ _ (B.binarySkew_unit L π hr)

omit [IsDiscreteValuationRing A] in
theorem WallMinimumData.binaryFamily_one (B : L.WallMinimumData π g) (hπ : π ≠ 0) :
    Point.mapHom L.gram (B.binaryOneEvaluation L π) (B.binaryFamilyPoint L π hπ)=B.point L π hπ := by
  rw [binaryFamilyPoint, binaryOneEvaluation, WallBinaryFamily.point_one]
  apply Point.matrix_injective L.gram
  rfl

variable {κ : Type u} [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- Binary shape kills the entire difference E-J on every residue-field extension. -/
theorem WallMinimumData.binary_scalar_zero
    (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2)
    (K : Type u) [CommRing K] (σ : κ →+* K) :
    (B.E-WallBinaryFamily.upperSkew B.E).map (σ.comp D.reduction)=0 := by
  exact WallBinaryFamily.upperSkew_scalar_zero _ _
    (by simp [D.reduction_uniformizer]) B.E (B.binary_shape hr).1
    (fun r s h => ((B.binary_shape hr).2 r s h).1)

/-- Reduction identifies the special fiber of the binary family with the affine line. -/
def WallMinimumData.binaryResidueIso (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2) :
    pullback (WallBinaryFamily.projection (WallBinaryFamily.upperSkew B.E) B.E)
      (Spec.map (CommRingCat.ofHom D.reduction)) ≅
      Spec (CommRingCat.of (MvPolynomial (Fin 1) κ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact WallBinaryFamily.fiberIso _ _ (B.binary_scalar_zero L D hr κ (RingHom.id κ))
    (B.binarySkew_unit L D.uniformizer hr)

/-- The geometric special fiber of the binary family is integral and connected. -/
theorem WallMinimumData.binaryGeometricFiber_integral
    (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2) :
    IsIntegral (pullback (WallBinaryFamily.projection (WallBinaryFamily.upperSkew B.E) B.E)
      (geometricResidueMap (A := A) D)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact WallBinaryFamily.fiber_integral _ _
    (B.binary_scalar_zero L D hr (AlgebraicClosure κ) (algebraMap κ _))
    (B.binarySkew_unit L D.uniformizer hr)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The lifted identity point is the retained group identity. -/
theorem isometryAlgebraMap_identity (m : ℕ) :
    affineMap (L.isometryAlgebraMap D m A 1) =
      (1 : affine (A := A) A ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Smooth (affine (A := A) A).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  apply (L.geometricDilatationSource_smoothPointsMulEquiv D m (affine (A := A) A)).injective
  rw [map_one]
  apply (NaiveOrthogonal.affinePointsMulEquiv L.gram A).injective
  refine Eq.trans ?_ (map_one (NaiveOrthogonal.affinePointsMulEquiv L.gram A)).symm
  change NaiveOrthogonal.affinePointsMulEquiv L.gram A
    (affineMap (L.isometryAlgebraMap D m A 1) ≫
      affineMap (L.geometricDilatationSourceCoordinateMap D m)) = 1
  have he :
      affineMap (L.isometryAlgebraMap D m A 1) ≫
          affineMap (L.geometricDilatationSourceCoordinateMap D m) =
        affineMap (NaiveOrthogonal.lift L.gram (1 : NaiveOrthogonal.Point L.gram A)) :=
    (affineMap_comp (L.geometricDilatationSourceCoordinateMap D m)
      (L.isometryAlgebraMap D m A 1)).symm.trans
        (congrArg (fun f => affineMap f) (L.isometryAlgebraMap_comparison D m A 1))
  exact (congrArg (fun p => NaiveOrthogonal.affinePointsMulEquiv L.gram A p) he).trans
    ((NaiveOrthogonal.affinePointsMulEquiv_affinePoint L.gram _).trans
      (NaiveOrthogonal.represented_lift L.gram _))

/-- The smooth coordinate algebra of the binary family gives the isometry in `eq2a`. -/
def WallMinimumData.binaryFamilyAlgebraMap
    (B : L.WallMinimumData D.uniformizer g) (m : ℕ) :
    (L.geometricDilatationStage D m).carrier →ₐ[A] B.BinaryRing L D.uniformizer := by
  letI := WallBinaryFamily.smooth (WallBinaryFamily.upperSkew B.E) B.E
  exact L.isometryAlgebraMap D m _
    (B.binaryFamilyPoint L D.uniformizer D.uniformizer_irreducible.ne_zero)

/-- Entire naive family is retained by the comparison. -/
theorem WallMinimumData.binaryFamily_comparison
    (B : L.WallMinimumData D.uniformizer g) (m : ℕ) :
    (B.binaryFamilyAlgebraMap L D m).comp (L.geometricDilatationSourceCoordinateMap D m)=
      NaiveOrthogonal.lift L.gram
        (B.binaryFamilyPoint L D.uniformizer D.uniformizer_irreducible.ne_zero) := by
  letI := WallBinaryFamily.smooth (WallBinaryFamily.upperSkew B.E) B.E
  exact L.isometryAlgebraMap_comparison D m _ _

/-- The binary family specializes at zero to the identity. -/
theorem WallMinimumData.binaryFamilyAlgebraMap_zero
    (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2) (m : ℕ) :
    (B.binaryZeroEvaluation L D.uniformizer hr).comp (B.binaryFamilyAlgebraMap L D m)=
      L.isometryAlgebraMap D m A 1 := by
  letI := WallBinaryFamily.smooth (WallBinaryFamily.upperSkew B.E) B.E
  rw [binaryFamilyAlgebraMap,isometryAlgebraMap_natural,B.binaryFamily_zero L _ _ hr]

/-- The binary family specializes at one to the selected binary factor. -/
theorem WallMinimumData.binaryFamilyAlgebraMap_one
    (B : L.WallMinimumData D.uniformizer g) (m : ℕ) :
    (B.binaryOneEvaluation L D.uniformizer).comp (B.binaryFamilyAlgebraMap L D m)=
      L.isometryAlgebraMap D m A (B.point L D.uniformizer D.uniformizer_irreducible.ne_zero) := by
  letI := WallBinaryFamily.smooth (WallBinaryFamily.upperSkew B.E) B.E
  rw [binaryFamilyAlgebraMap,isometryAlgebraMap_natural,B.binaryFamily_one L _ _]

/-- The binary factor and the identity lie in the same geometric component. -/
theorem WallMinimumData.binary_identity_component
    (B : L.WallMinimumData D.uniformizer g) (hr : B.rank=2) (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ z : Spec (CommRingCat.of (AlgebraicClosure κ)),
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ A (Algebra.ofId A (AlgebraicClosure κ))
        (L.isometryAlgebraMap D m A (B.point L D.uniformizer D.uniformizer_irreducible.ne_zero)) z) =
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ A (Algebra.ofId A (AlgebraicClosure κ))
        (L.isometryAlgebraMap D m A 1) z) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro z
  let S := B.BinaryRing L D.uniformizer
  letI : IsIntegral ((Over.pullback (geometricResidueMap (A := A) D)).obj
      (affine (A := A) S)).left := B.binaryGeometricFiber_integral L D hr
  let ρ : A →ₐ[A] AlgebraicClosure κ := Algebra.ofId _ _
  let familyMap := B.binaryFamilyAlgebraMap L D m
  let f := ((Over.pullback (geometricResidueMap (A := A) D)).map (affineMap familyMap)).left
  have he := scheme_connectedFamily_classes f
    (geometricAlgebraPoint D S A ρ (B.binaryOneEvaluation L D.uniformizer) z)
    (geometricAlgebraPoint D S A ρ (B.binaryZeroEvaluation L D.uniformizer hr) z)
  have h1 := geometricAlgebraPoint_map D (L.geometricDilatationStage D m).carrier A S
    ρ (B.binaryOneEvaluation L D.uniformizer) familyMap
  have h0 := geometricAlgebraPoint_map D (L.geometricDilatationStage D m).carrier A S
    ρ (B.binaryZeroEvaluation L D.uniformizer hr) familyMap
  rw [B.binaryFamilyAlgebraMap_one L D m] at h1
  rw [B.binaryFamilyAlgebraMap_zero L D hr m] at h0
  have e1 := congrArg (fun h => L.geometricComponentClass D m (h z)) h1
  have e0 := congrArg (fun h => L.geometricComponentClass D m (h z)) h0
  simp only [Scheme.Hom.comp_apply] at e1 e0
  exact e1.symm.trans (he.trans e0)

/-- If the minimum-scale block selected for g is binary, its factor lies in the
geometric identity component. -/
theorem uniformizerWallMinimumPoint_binary_identity_component
    (g : NaiveOrthogonal.Point L.gram A) (hg : g ≠ 1)
    (hr : (L.wallMinimumData D.uniformizer D.uniformizer_irreducible g
      (fun hm => hg ((L.wallPoint_matrix_eq_one_iff g).mp hm))).rank=2) (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ z : Spec (CommRingCat.of (AlgebraicClosure κ)),
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ A (Algebra.ofId A (AlgebraicClosure κ))
        (L.isometryAlgebraMap D m A (L.uniformizerWallMinimumPoint D g hg)) z) =
    L.geometricComponentClass D m
      (geometricAlgebraPoint D _ A (Algebra.ofId A (AlgebraicClosure κ))
        (L.isometryAlgebraMap D m A 1) z) :=
  (L.wallMinimumData D.uniformizer D.uniformizer_irreducible g
    (fun hm => hg ((L.wallPoint_matrix_eq_one_iff g).mp hm))).binary_identity_component L D hr m

end LocalDensityMass.BasedLattice
