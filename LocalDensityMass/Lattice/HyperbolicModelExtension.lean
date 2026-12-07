import LocalDensityMass.Geometry.Components.OddComponents.TwistIntegralIsometry
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Extension of the integral model in `lem:beta-hyperbolic-extension`.
The comparison uses the finite orthogonal sum from `eq2a`, including the
empty sum. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj Matrix Classical
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (t : Fin k → ℕ)

-- This is the index equivalence of the public twistCoordinates, not a new sum.
private def hyperbolicIndex : (Fin n ⊕ (Fin 2 × Fin k)) ≃ Fin (n+2*k) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- Identity on every added plane, in the same finite-sum coordinates. -/
def hyperbolicMatrixExtension {T : Type u} [CommRing T]
    (P : Matrix (Fin n) (Fin n) T) : Matrix (Fin (n+2*k)) (Fin (n+2*k)) T :=
  Matrix.reindexAlgEquiv T T (hyperbolicIndex (n := n) (k := k))
    (Matrix.fromBlocks P 0 0 1)

private theorem matrixExtension_mul {T : Type u} [CommRing T]
    (P Q : Matrix (Fin n) (Fin n) T) :
    hyperbolicMatrixExtension (k := k) (P*Q) =
      hyperbolicMatrixExtension (k := k) P * hyperbolicMatrixExtension Q := by
  simp only [hyperbolicMatrixExtension, ← map_mul, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul]

private theorem matrixExtension_one {T : Type u} [CommRing T] :
    hyperbolicMatrixExtension (n := n) (k := k) (1 : Matrix (Fin n) (Fin n) T) = 1 := by
  simp [hyperbolicMatrixExtension, Matrix.fromBlocks_one]

private theorem matrixExtension_map {T U : Type u} [CommRing T] [CommRing U]
    (φ : T →+* U) (P : Matrix (Fin n) (Fin n) T) :
    (hyperbolicMatrixExtension (k := k) P).map φ =
      hyperbolicMatrixExtension (k := k) (P.map φ) := by
  ext i j
  simp only [hyperbolicMatrixExtension, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rcases (hyperbolicIndex (n := n) (k := k)).symm i with a|a <;>
    rcases (hyperbolicIndex (n := n) (k := k)).symm j with b|b <;>
    simp [Matrix.fromBlocks, Matrix.map_apply, Matrix.one_apply]

/-- Both coordinate blocks, including the added identity block, are literal. -/
theorem hyperbolicMatrixExtension_coordinates {T : Type u} [CommRing T]
    (P : Matrix (Fin n) (Fin n) T) (x : Fin n → T) (y : Fin k → Fin 2 → T) :
    (hyperbolicMatrixExtension (k := k) P).mulVec (twistCoordinates (x,y)) =
      twistCoordinates (P.mulVec x,y) := by
  let e := hyperbolicIndex (n := n) (k := k)
  change ((Matrix.fromBlocks P 0 0 1).submatrix e.symm e.symm).mulVec
    ((Sum.elim x (fun p => y p.2 p.1)) ∘ e.symm) =
      ((Sum.elim (P.mulVec x) (fun p => y p.2 p.1)) ∘ e.symm)
  rw [Matrix.submatrix_mulVec_equiv]
  have hv : ((Sum.elim x (fun p => y p.2 p.1)) ∘ e.symm) ∘ e =
      Sum.elim x (fun p => y p.2 p.1) := by
    funext a
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Equiv.symm_symm, hv, Matrix.fromBlocks_mulVec]
  simp

private def hyperbolicPlanes : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) A :=
  Matrix.blockDiagonal fun j => D.uniformizer^(t j) • !![0,1;1,0]

private theorem hyperbolicGram_blocks :
    (multiHyperbolicSum D L t).gram =
      Matrix.reindexAlgEquiv A A (hyperbolicIndex (n := n) (k := k))
        (Matrix.fromBlocks L.gram 0 0 (hyperbolicPlanes D t)) := by
  change Matrix.reindex _ _ (Matrix.fromBlocks L.gram 0 0
    (Matrix.blockDiagonal fun j => D.uniformizer^(t j) •
      !![2*(0:A),1+2*0;1+2*0,2*0])) = _
  simp [hyperbolicPlanes, Matrix.coe_reindexAlgEquiv] <;> rfl

/-- Construct the h point using both extended inverse matrices. -/
def hyperbolicNaivePoint {T : Type u} [CommRing T] [Algebra A T]
    (p : NaiveOrthogonal.Point L.gram T) :
    NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T where
  matrix := hyperbolicMatrixExtension p.matrix
  inverse := hyperbolicMatrixExtension p.inverse
  mul_inverse := by rw [← matrixExtension_mul, p.mul_inverse, matrixExtension_one]
  inverse_mul := by rw [← matrixExtension_mul, p.inverse_mul, matrixExtension_one]
  gram_eq := by
    rw [hyperbolicGram_blocks L D t]
    change (Matrix.reindex _ _ (Matrix.fromBlocks p.matrix 0 0 1)).transpose *
      (Matrix.reindex _ _ (Matrix.fromBlocks L.gram 0 0 (hyperbolicPlanes D t))).map
        (algebraMap A T) * Matrix.reindex _ _ (Matrix.fromBlocks p.matrix 0 0 1) = _
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.transpose_submatrix, ← Matrix.submatrix_map,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_map, Matrix.map_zero, Matrix.map_one, map_zero, map_one,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one, p.gram_eq]

/-- The forward matrix in coordinates. -/
theorem hyperbolicNaivePoint_matrix {T : Type u} [CommRing T] [Algebra A T]
    (p : NaiveOrthogonal.Point L.gram T) :
    (L.hyperbolicNaivePoint D t p).matrix = hyperbolicMatrixExtension p.matrix := rfl

/-- The inverse matrix uses the same identity extension. -/
theorem hyperbolicNaivePoint_inverse {T : Type u} [CommRing T] [Algebra A T]
    (p : NaiveOrthogonal.Point L.gram T) :
    (L.hyperbolicNaivePoint D t p).inverse = hyperbolicMatrixExtension p.inverse := rfl

/-- The literal extension is a homomorphism on every scalar algebra. -/
def hyperbolicNaivePointHom (T : Type u) [CommRing T] [Algebra A T] :
    NaiveOrthogonal.Point L.gram T →* NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram T where
  toFun := L.hyperbolicNaivePoint D t
  map_one' := by apply NaiveOrthogonal.Point.ext <;> exact matrixExtension_one
  map_mul' p q := by
    apply NaiveOrthogonal.Point.ext <;> exact matrixExtension_mul _ _

private theorem naivePoint_natural {T U : Type u} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] (φ : T →ₐ[A] U) (p : NaiveOrthogonal.Point L.gram T) :
    (L.hyperbolicNaivePoint D t p).map _ φ =
      L.hyperbolicNaivePoint D t (p.map _ φ) := by
  apply NaiveOrthogonal.Point.ext <;> exact matrixExtension_map φ.toRingHom _

local notation "M" => multiHyperbolicSum D L t
local notation "NL" => Over.mk (NaiveOrthogonal.projection L.gram)
local notation "NM" => Over.mk (NaiveOrthogonal.projection (BasedLattice.gram (multiHyperbolicSum D L t)))
local instance naiveLGroup : GrpObj NL := NaiveOrthogonal.groupObject L.gram
local instance naiveMGroup : GrpObj NM := NaiveOrthogonal.groupObject (M).gram

/-- Universal matrix point constructs the regular naive extension. -/
def hyperbolicNaiveExtension : NL ⟶ NM :=
  (NaiveOrthogonal.schemeRepresented (M).gram).homEquiv.symm
    (L.hyperbolicNaivePoint D t
      ((NaiveOrthogonal.schemeRepresented L.gram).homEquiv (𝟙 NL)))

private theorem naiveExtension_points (X : Over (NaiveOrthogonal.Base (A := A))) (g : X ⟶ NL) :
    (NaiveOrthogonal.schemePointsMulEquiv (M).gram X) (g ≫ L.hyperbolicNaiveExtension D t) =
      L.hyperbolicNaivePointHom D t _ ((NaiveOrthogonal.schemePointsMulEquiv L.gram X) g) := by
  change NaiveOrthogonal.represented (M).gram
    (NaiveOrthogonal.overHomEquiv (M).gram X (g ≫ L.hyperbolicNaiveExtension D t)) = _
  rw [NaiveOrthogonal.overHomEquiv_comp, NaiveOrthogonal.represented_natural]
  have hu : NaiveOrthogonal.represented (M).gram
      (NaiveOrthogonal.overHomEquiv (M).gram NL (L.hyperbolicNaiveExtension D t)) =
      L.hyperbolicNaivePoint D t
        (NaiveOrthogonal.represented L.gram (NaiveOrthogonal.overHomEquiv L.gram NL (𝟙 NL))) :=
    (NaiveOrthogonal.schemeRepresented (M).gram).homEquiv.apply_symm_apply _
  rw [hu, naivePoint_natural]
  congr 1

private theorem naiveExtension_post_mul (X : Over (NaiveOrthogonal.Base (A := A)))
    (x y : X ⟶ NL) :
    (x*y) ≫ L.hyperbolicNaiveExtension D t =
      (x ≫ L.hyperbolicNaiveExtension D t) * (y ≫ L.hyperbolicNaiveExtension D t) := by
  apply (NaiveOrthogonal.schemePointsMulEquiv (M).gram X).injective
  simp only [naiveExtension_points, map_mul]

/-- The regular naive map respects the represented group structures. -/
theorem hyperbolicNaiveExtension_isMonHom : IsMonHom (L.hyperbolicNaiveExtension D t) where
  one_hom := by
    apply (NaiveOrthogonal.schemePointsMulEquiv (M).gram (𝟙_ _)).injective
    change (NaiveOrthogonal.schemePointsMulEquiv (M).gram _)
      ((1 : 𝟙_ _ ⟶ NL) ≫ L.hyperbolicNaiveExtension D t) =
        (NaiveOrthogonal.schemePointsMulEquiv (M).gram _) (1 : 𝟙_ _ ⟶ NM)
    rw [naiveExtension_points, map_one, map_one, map_one]
  mul_hom := by
    have ht : lift (fst NL NL ≫ L.hyperbolicNaiveExtension D t)
        (snd NL NL ≫ L.hyperbolicNaiveExtension D t) =
        (L.hyperbolicNaiveExtension D t ⊗ₘ L.hyperbolicNaiveExtension D t) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, ht] using
      naiveExtension_post_mul L D t (NL ⊗ NL) (fst NL NL) (snd NL NL)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
local instance stageLGroup (m : ℕ) : GrpObj ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)) := (L.geometricDilatationStage D m).group
local instance stageMGroup (m : ℕ) : GrpObj ((AffineEtaleReduction.affine (A := A) ((M).geometricDilatationStage D m).carrier)) := ((M).geometricDilatationStage D m).group

/-- Eq2a on the terminal smooth source constructs the model extension. -/
def hyperbolicModelExtension (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) : (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ⟶ (AffineEtaleReduction.affine (A := A) ((M).geometricDilatationStage D mM).carrier) := by
  letI : Smooth ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom := (L.geometricDilatationStage_terminalSmooth D mL hmL).2.2
  exact ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier))).symm
    (L.geometricDilatationSourceComparisonOver D mL ≫ L.hyperbolicNaiveExtension D t)

/-- Entire naive comparison, rather than selected matrix coordinates. -/
theorem hyperbolicModelExtension_comparison (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    L.hyperbolicModelExtension D t mL mM hmL ≫ (M).geometricDilatationSourceComparisonOver D mM =
      L.geometricDilatationSourceComparisonOver D mL ≫ L.hyperbolicNaiveExtension D t := by
  letI : Smooth ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom := (L.geometricDilatationStage_terminalSmooth D mL hmL).2.2
  exact ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier))).apply_symm_apply _

/-- Uniqueness for the same full comparison. -/
theorem hyperbolicModelExtension_unique (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) (e : (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ⟶ (AffineEtaleReduction.affine (A := A) ((M).geometricDilatationStage D mM).carrier))
    (he : e ≫ (M).geometricDilatationSourceComparisonOver D mM =
      L.geometricDilatationSourceComparisonOver D mL ≫ L.hyperbolicNaiveExtension D t) :
    e = L.hyperbolicModelExtension D t mL mM hmL := by
  letI : Smooth ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom := (L.geometricDilatationStage_terminalSmooth D mL hmL).2.2
  apply ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier))).injective
  exact he.trans (L.hyperbolicModelExtension_comparison D t mL mM hmL).symm

/-- The retained group laws are reflected through eq2a on smooth tests. -/
theorem hyperbolicModelExtension_isMonHom (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    IsMonHom (L.hyperbolicModelExtension D t mL mM hmL) := by
  letI : Smooth ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom := (L.geometricDilatationStage_terminalSmooth D mL hmL).2.2
  letI := L.geometricDilatationSourceComparison_isMonHom D mL
  letI := (M).geometricDilatationSourceComparison_isMonHom D mM
  letI := L.hyperbolicNaiveExtension_isMonHom D t
  have hm (X : Over (NaiveOrthogonal.Base (A := A))) [Smooth X.hom] (x y : X ⟶ (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)) :
      (x*y) ≫ L.hyperbolicModelExtension D t mL mM hmL =
        (x ≫ L.hyperbolicModelExtension D t mL mM hmL) *
        (y ≫ L.hyperbolicModelExtension D t mL mM hmL) := by
    apply ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM X).injective
    change ((x*y) ≫ L.hyperbolicModelExtension D t mL mM hmL) ≫
      (M).geometricDilatationSourceComparisonOver D mM =
        ((x ≫ L.hyperbolicModelExtension D t mL mM hmL) *
          (y ≫ L.hyperbolicModelExtension D t mL mM hmL)) ≫
            (M).geometricDilatationSourceComparisonOver D mM
    simp only [Category.assoc, hyperbolicModelExtension_comparison, MonObj.mul_comp]
  constructor
  · letI : Smooth (𝟙_ (Over (NaiveOrthogonal.Base (A := A)))).hom := by
      change Smooth (𝟙 (NaiveOrthogonal.Base (A := A)))
      infer_instance
    apply ((M).geometricDilatationSource_smoothSchemeHomEquiv D mM (𝟙_ _)).injective
    change (η[AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier] ≫
      L.hyperbolicModelExtension D t mL mM hmL) ≫
        (M).geometricDilatationSourceComparisonOver D mM =
      η[AffineEtaleReduction.affine (A := A) ((M).geometricDilatationStage D mM).carrier] ≫
        (M).geometricDilatationSourceComparisonOver D mM
    rw [Category.assoc, hyperbolicModelExtension_comparison]
    simp only [← Category.assoc, IsMonHom.one_hom]

  · letI : Smooth ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ⊗ (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom := by
      change Smooth (pullback.fst ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom ≫ ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)).hom)
      infer_instance
    have ht : lift
        (fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)
          (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ≫
            L.hyperbolicModelExtension D t mL mM hmL)
        (snd (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)
          (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ≫
            L.hyperbolicModelExtension D t mL mM hmL) =
        (L.hyperbolicModelExtension D t mL mM hmL ⊗ₘ
          L.hyperbolicModelExtension D t mL mM hmL) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simpa only [Hom.mul_def, lift_fst_snd, Category.id_comp, ht] using
      hm ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier) ⊗ (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)) (fst ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)) ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier))) (snd ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)) ((AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)))

/-- Every A-algebra, including nonsmooth ones, sees both extended matrices. -/
theorem hyperbolicModelExtension_naivePoint (mL mM : ℕ)
    (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL)
    {T : Type u} [CommRing T] [Algebra A T]
    (x : AffineEtaleReduction.affine (A := A) T ⟶ (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D mL).carrier)) :
    (M).stageNaivePoint D mM (x ≫ L.hyperbolicModelExtension D t mL mM hmL) =
      L.hyperbolicNaivePoint D t (L.stageNaivePoint D mL x) := by
  rw [(M).stageNaivePoint_eq_affinePoints, L.stageNaivePoint_eq_affinePoints]
  have h := naiveExtension_points L D t _ (x ≫ L.geometricDilatationSourceComparisonOver D mL)
  rw [Category.assoc, ← L.hyperbolicModelExtension_comparison D t mL mM hmL,
    ← Category.assoc] at h
  have he := congrArg (NaiveOrthogonal.Point.map _ (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom) h
  exact he.trans (naivePoint_natural L D t (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom _)

end LocalDensityMass.BasedLattice
