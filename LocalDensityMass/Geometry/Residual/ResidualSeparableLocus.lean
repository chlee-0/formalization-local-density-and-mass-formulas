import LocalDensityMass.Foundations.AffineGeometry.Coordinates.PolynomialSeparableOpen
import LocalDensityMass.Geometry.Residual.ResidualSeparableSquare

/-! H0 universal residual matrices and coefficient squares.
A fixed ordinary open is constructed; its nonemptiness reduces to ONE separable point, whose existence is not supplied or proved here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix Module MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory

/-- Basis comparison, isolated before specializing to the residual carrier. -/
private theorem matrixToLin_charpoly {k V Idx : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx k V) (M : Matrix Idx Idx k) :
    M.charpoly = (Matrix.toLin b b M).charpoly := by
  have hcancel : LinearMap.toMatrix b b (Matrix.toLin b b M) = M :=
    (LinearMap.toMatrix b b).apply_symm_apply M
  exact (congrArg Matrix.charpoly hcancel).symm.trans
    (LinearMap.charpoly_toMatrix (Matrix.toLin b b M) b)

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance locusHAffine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance locusHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance locusHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance locusFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance locusFactorGroup (i : ℕ) : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
local instance locusFullGroup (i : ℕ) : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i

/-- Entire residual coordinate map, through the H0 inclusion,
factor projection and true reduced-to-full inclusion. -/
def residualIdentityQuadraticCoordinates (i : ℕ) :
    L.residualQuadraticRing D i →ₐ[κ] L.residualIdentityRing D :=
  AffineEtaleReduction.coordinates (L.residualQuadraticRing D i)
    (L.residualIdentityInclusion D ≫ L.residualProductProjection D i ≫
      L.residualReducedQuadraticInclusionOver D i)

/-- Universal forward matrix on the same residual basis. -/
def residualIdentityUniversalMatrix (i : ℕ) :
    Matrix (Fin (L.residualDimension D i)) (Fin (L.residualDimension D i)) (L.residualIdentityRing D) := by
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (L.residualIdentityQuadraticCoordinates D i)).val.matrix

/-- Both inverse matrices specialize to the full point. -/
theorem residualIdentityQuadraticCoordinates_point (i : ℕ) (K : Type u) [Field K] [Algebra κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) :
    letI := L.residualModule D i
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((AffineEtaleReduction.coordinates (L.residualIdentityRing D) p).comp
        (L.residualIdentityQuadraticCoordinates D i)) =
      L.residualReducedFullPointHom D i
        (p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i) := by
  letI := L.residualModule D i
  change _ = QuadraticOrthogonal.affinePointsMulEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) ((p ≫ L.residualIdentityInclusion D ≫
      L.residualProductProjection D i) ≫ L.residualReducedQuadraticInclusionOver D i)
  rw [QuadraticOrthogonal.affinePointsMulEquiv_coordinates]
  congr 1
  unfold residualIdentityQuadraticCoordinates
  have h := AffineEtaleReduction.coordinates_comp (L.residualQuadraticRing D i)
    (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p)
    (L.residualIdentityInclusion D ≫ L.residualProductProjection D i ≫
      L.residualReducedQuadraticInclusionOver D i)
  have hp : AffineEtaleReduction.affineMap
      (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p) = p :=
    AffineEtaleReduction.affineMap_coordinates (L.residualIdentityRing D) p
  rw [hp] at h
  apply AlgHom.ext
  intro r
  have hr := congrArg (fun f : L.residualQuadraticRing D i →ₐ[κ] K => f r) h.symm
  dsimp only [residualQuadraticRing,residualQuadraticRing_commRing,
    residualQuadraticRing_algebra] at hr ⊢
  have hassoc :
      (p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i) ≫
        L.residualReducedQuadraticInclusionOver D i =
      p ≫ L.residualIdentityInclusion D ≫ L.residualProductProjection D i ≫
        L.residualReducedQuadraticInclusionOver D i := by
    simp only [Category.assoc]
  have ht := congrArg
    (fun q : AffineEtaleReduction.affine (A := κ) K ⟶
        Over.mk (L.residualQuadraticProjection D i) =>
      AffineEtaleReduction.coordinates
        (QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i) (L.residualQuadratic D i)) q)
    hassoc
  have htr := congrArg
    (fun f : QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) →ₐ[κ] K => f r) ht
  exact hr.trans htr.symm

/-- Exact linear-operator specialization on every receiving field. -/
theorem residualIdentityUniversalMatrix_toLin (i : ℕ) (K : Type u) [Field K] [Algebra κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) :
    letI := L.residualModule D i
    Matrix.toLin ((L.residualQuadraticBasis D i).baseChange K) ((L.residualQuadraticBasis D i).baseChange K)
      ((L.residualIdentityUniversalMatrix D i).map
        (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p)) =
      L.residualIdentityFieldOperator D i K p := by
  letI := L.residualModule D i
  have h := L.residualIdentityQuadraticCoordinates_point D i K p
  have hn := QuadraticOrthogonal.represented_natural
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p)
    (L.residualIdentityQuadraticCoordinates D i)
  have hfull := hn.symm.trans h
  have hm := congrArg (fun q : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K => q.val.matrix) hfull
  change Matrix.toLin _ _ _ = Matrix.toLin _ _ _
  exact congrArg (Matrix.toLin ((L.residualQuadraticBasis D i).baseChange K)
    ((L.residualQuadraticBasis D i).baseChange K)) hm

def residualIdentityUniversalCharpoly (i : ℕ) : Polynomial (L.residualIdentityRing D) :=
  (L.residualIdentityUniversalMatrix D i).charpoly

theorem residualIdentityUniversalCharpoly_monic (i : ℕ) :
    (L.residualIdentityUniversalCharpoly D i).Monic := Matrix.charpoly_monic _

/-- Entire characteristic-polynomial coefficient square, not merely roots
or eigenvalue labels. The receiving operator is retained. -/
theorem residualIdentityUniversalCharpoly_point (i : ℕ) (K : Type u) [Field K] [Algebra κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) :
    letI := L.residualModule D i
    letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
      Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
    (L.residualIdentityUniversalCharpoly D i).map
      (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p).toRingHom =
      (L.residualIdentityFieldOperator D i K p).charpoly := by
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) :=
    Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  rw [residualIdentityUniversalCharpoly,← Matrix.charpoly_map]
  let b := (L.residualQuadraticBasis D i).baseChange K
  let M := (L.residualIdentityUniversalMatrix D i).map
    (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p)
  change M.charpoly = (L.residualIdentityFieldOperator D i K p).charpoly
  have hlin : Matrix.toLin b b M = L.residualIdentityFieldOperator D i K p :=
    L.residualIdentityUniversalMatrix_toLin D i K p
  rw [← hlin]
  exact matrixToLin_charpoly b M

/-- One regular function for the entire finite residual support.
The empty-support product is one. -/
def residualIdentitySeparableElement : L.residualIdentityRing D :=
  ∏ i ∈ L.residualIndices D, PolynomialSeparableOpen.separabilityElement
    (L.residualIdentityUniversalCharpoly D i)

/-- Exact whole-field evaluation criterion for the constructed regular function. -/
theorem residualIdentitySeparableElement_point (K : Type u) [Field K] [Algebra κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D) :
    AffineEtaleReduction.coordinates (L.residualIdentityRing D) p
      (L.residualIdentitySeparableElement D) ≠ 0 ↔
      ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite K (K ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange K)
      (L.residualIdentityFieldOperator D i.val K p).charpoly.Separable := by
  unfold residualIdentitySeparableElement
  refine (PolynomialSeparableOpen.family_element_ne_zero_iff (L.residualIndices D)
    (fun i => L.residualIdentityUniversalCharpoly D i)
    (fun i _ => L.residualIdentityUniversalCharpoly_monic D i)
    (AffineEtaleReduction.coordinates (L.residualIdentityRing D) p).toRingHom).trans ?_
  constructor
  · intro h i
    have hi := h i.val i.property
    rw [L.residualIdentityUniversalCharpoly_point D i.val K p] at hi
    exact hi
  · intro h i hi
    rw [L.residualIdentityUniversalCharpoly_point D i K p]
    exact h ⟨i,hi⟩

/-- The affine-scheme point lies in the constructed basic open
exactly when its entire coordinate evaluation is nonzero. -/
theorem residualIdentityPoint_mem_basicOpen (K : Type u) [Field K] [Algebra κ K]
    (p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D)
    (r : L.residualIdentityRing D) :
    p.left (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen r ↔
      AffineEtaleReduction.coordinates (L.residualIdentityRing D) p r ≠ 0 := by
  conv_lhs => rw [← AffineEtaleReduction.affineMap_coordinates (L.residualIdentityRing D) p]
  rw [show IsLocalRing.closedPoint K = GeometricImagePoint.prime (AlgHom.id K K) from Subsingleton.elim _ _]
  rfl

/-- Entire scalar projection equation for the same retained point comparison. -/
theorem residualIdentityGeometricPointEquiv_left
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) :
    (L.residualIdentityGeometricPointEquiv D x).left = x.left ≫
      pullback.fst (L.residualIdentityObject D).hom
        (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)) := by
  change (𝟙 _ ≫ x.left) ≫ _ = _
  rw [Category.id_comp]

/-- A fixed open of same true canonical H0. No open certificate is input. -/
def residualIdentityGeometricSeparableLocus : Set
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)).left :=
  (pullback.fst (L.residualIdentityObject D).hom
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))) ⁻¹'
      (↑(PrimeSpectrum.basicOpen (L.residualIdentitySeparableElement D)) : Set (PrimeSpectrum (L.residualIdentityRing D)))

theorem residualIdentityGeometricSeparableLocus_open : IsOpen (L.residualIdentityGeometricSeparableLocus D) :=
  (PrimeSpectrum.basicOpen (L.residualIdentitySeparableElement D)).isOpen.preimage
    (pullback.fst (L.residualIdentityObject D).hom
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).continuous

/-- EXACT field-point criterion for the constructed ordinary scheme open. -/
theorem residualIdentityGeometricSeparableLocus_point
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) :
    x.left (IsLocalRing.closedPoint (AlgebraicClosure κ)) ∈ L.residualIdentityGeometricSeparableLocus D ↔
      ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable := by
  change ((x.left ≫ pullback.fst (L.residualIdentityObject D).hom
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ)))
    (IsLocalRing.closedPoint (AlgebraicClosure κ))) ∈ PrimeSpectrum.basicOpen _ ↔ _
  rw [← L.residualIdentityGeometricPointEquiv_left D x]
  exact (L.residualIdentityPoint_mem_basicOpen D _ _ _).trans
    (L.residualIdentitySeparableElement_point D _ _)

/-- Nonemptiness of the constructed open is exactly existence of ONE
separable point. The existence side remains a obligation. -/
theorem residualIdentityGeometricSeparableLocus_nonempty_iff :
    (L.residualIdentityGeometricSeparableLocus D).Nonempty ↔
      ∃ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D),
        ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable := by
  constructor
  · intro hn
    let K := AlgebraicClosure κ
    let H := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)
    letI : LocallyOfFiniteType H.hom := (GeometricComponentModel.field_geometry (K := K) _).2
    letI : JacobsonSpace H.left := @LocallyOfFiniteType.jacobsonSpace H.left (Spec (.of K)) H.hom inferInstance inferInstance
    obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints hn (L.residualIdentityGeometricSeparableLocus_open D).isLocallyClosed
    let x := (ComponentAffine.sameFieldTestIso (k := K)).hom ≫ GroupFlatOpen.point y hc
    refine ⟨x,(L.residualIdentityGeometricSeparableLocus_point D x).mp ?_⟩
    have hv : x.left (IsLocalRing.closedPoint K) = y := GroupFlatOpen.point_value y hc
    rw [hv]
    exact hy
  · rintro ⟨x,hx⟩
    exact ⟨x.left (IsLocalRing.closedPoint _),(L.residualIdentityGeometricSeparableLocus_point D x).mpr hx⟩

/-- The SQUARE criterion now receives only ONE point
with separable active characteristic polynomials, not a supplied open. -/
theorem residualIdentityGeometric_square_dominant_of_regular_point
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D))
    (hs : ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable) :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left := by
  apply L.residualIdentityGeometric_square_dominant_of_charpoly_open D
    (L.residualIdentityGeometricSeparableLocus D) (L.residualIdentityGeometricSeparableLocus_open D)
    ((L.residualIdentityGeometricSeparableLocus_nonempty_iff D).mpr ⟨x,hs⟩)
  exact fun y hy => (L.residualIdentityGeometricSeparableLocus_point D y).mp hy

/-- Empty support discharges nonemptiness internally. No spectral
point or open is supplied in this boundary case. -/
theorem residualIdentityGeometric_square_dominant_of_empty_support
    (he : L.residualIndices D = ∅) :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left := by
  apply L.residualIdentityGeometric_square_dominant_of_regular_point D 1
  intro i
  have hi : i.val ∈ (∅ : Finset ℕ) :=
    (congrArg (fun s : Finset ℕ => i.val ∈ s) he).mp i.property
  exact False.elim (Finset.notMem_empty _ hi)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance locusQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance locusNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance locusFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance locusFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj

/-- Same true reduced q-kernel endpoint under ONE explicit regular point. Its existence is OPEN in general. The open itself is OWN. -/
theorem quotientGeometricReducedKernel_eq_one_of_residual_regular_point
    (x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D))
    (hs : ∀ i : ↑(L.residualIndices D),
      letI := L.residualModule D i.val
      letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) :=
        Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
      (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ)
        (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable) :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)), p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1) ∧
    Nonempty ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))) := by
  exact L.quotientGeometricReducedKernel_eq_one_of_target_square D m hm
    (L.residualIdentityGeometric_square_dominant_of_regular_point D x hs)
end LocalDensityMass.BasedLattice
