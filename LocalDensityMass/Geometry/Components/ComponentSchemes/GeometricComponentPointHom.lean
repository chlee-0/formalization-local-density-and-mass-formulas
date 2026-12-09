import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Entire geometric comparison coordinates and their point
homomorphism, from same idempotents and component projection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The geometric group is identified with its same right tensor Spec. -/
def geometricAffineIso (m : ℕ) :
    letI := L.geometricComponentRingAlgebra D m
    L.geometricModelGroup D m ≅ AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  exact GroupFiberNeighborhood.tensorOverIso (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

/-- This is EXACTLY the retained geometric Spec isomorphism on entire schemes. -/
theorem geometricAffineIso_hom (m : ℕ) :
    letI := L.geometricComponentRingAlgebra D m
    (L.geometricAffineIso D m).hom.left = (L.geometricComponentSpecIso D m).hom := rfl

/-- Field point coordinates retain the entire geometric point. -/
def geometricTensorPointCoordinates (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI := L.geometricComponentRingAlgebra D m
    L.geometricComponentRing D m →ₐ[AlgebraicClosure κ] AlgebraicClosure κ := by
  letI := L.geometricComponentRingAlgebra D m
  exact ComponentAffine.fieldPointCoordinates (p ≫ (L.geometricAffineIso D m).hom)

/-- Its prime kernel has same component class. -/
theorem geometricTensorPointCoordinates_class (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.geometricComponentRingAlgebra D m
    L.geometricPrimeComponent D m
      (PrimeSpectrum.comap (L.geometricTensorPointCoordinates D m p).toRingHom ⟨⊥, inferInstance⟩) =
      L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  have h := ComponentAffine.fieldPointCoordinates_spec (p ≫ (L.geometricAffineIso D m).hom)
  have hz : (⟨⊥, inferInstance⟩ : PrimeSpectrum (AlgebraicClosure κ)) = closedPoint (AlgebraicClosure κ) :=
    Subsingleton.elim _ _
  change L.geometricComponentClass D m
      ((L.geometricComponentSpecIso D m).inv
        (Spec.map (CommRingCat.ofHom (L.geometricTensorPointCoordinates D m p).toRingHom)
          (⟨⊥, inferInstance⟩ : PrimeSpectrum (AlgebraicClosure κ)))) = _
  change Spec.map (CommRingCat.ofHom (L.geometricTensorPointCoordinates D m p).toRingHom) =
    p.left ≫ (L.geometricAffineIso D m).hom.left at h
  rw [h, hz, geometricAffineIso_hom]
  exact congrArg (L.geometricComponentClass D m)
    (congrArg (fun f : L.geometricFiber D m ⟶ L.geometricFiber D m =>
      f (p.left (closedPoint (AlgebraicClosure κ)))) (L.geometricComponentSpecIso D m).hom_inv_id)

/-- Every split function evaluates at the old component class. -/
theorem geometricTensorPointCoordinates_component (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (f : L.splitComponentAlgebra D m) :
    letI := L.geometricComponentRingAlgebra D m
    L.geometricTensorPointCoordinates D m p (L.splitComponentCoordinateMap D m f) =
      f (L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ)))) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  change L.geometricTensorPointCoordinates D m p
    (FiniteComponentIdempotents.splitAlgebraMap (L.geometricPrimeComponent D m)
      (L.geometricPrimeComponent_continuous D m) f) = _
  rw [FiniteComponentIdempotents.splitAlgebraMap_evaluation, geometricTensorPointCoordinates_class]

/-- The old point classes obey the retained component product. -/
theorem geometricPoint_class_mul (m : ℕ)
    (p q : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI := L.geometricGroupObject D m
    L.componentMulClass D m
      (L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))))
      (L.geometricComponentClass D m (q.left (closedPoint (AlgebraicClosure κ)))) =
      L.geometricComponentClass D m ((p * q).left (closedPoint (AlgebraicClosure κ))) := by
  letI := L.geometricGroupObject D m
  rw [← componentClassesEquiv_projection, ← componentClassesEquiv_projection,
    ← componentClassesEquiv_projection]
  change L.componentClassesEquiv D m
    ((L.componentClassesEquiv D m).symm (L.componentClassesEquiv D m
      (L.componentProjection D m p)) *
     (L.componentClassesEquiv D m).symm (L.componentClassesEquiv D m
      (L.componentProjection D m q))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← map_mul]

/-- Geometric-point hom into the same target coordinate-point group.
All coefficients are component values, rather than a law input. -/
def geometricComponentPointHom (m : ℕ) :
    letI := L.geometricGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    ComponentPointGroup.Points (L.geometricModelGroup D m) →*
      (L.invariantComponentAlgebra D m →ₐ[κ] AlgebraicClosure κ) := by
  letI := L.geometricGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  let ev (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :=
    (Pi.evalAlgHom κ (fun _ : L.geometricComponents D m => AlgebraicClosure κ)
      (L.geometricComponentClass D m (p.left (closedPoint (AlgebraicClosure κ))))).comp
        (L.invariantComponentAlgebra D m).val
  exact {
    toFun := ev
    map_one' := by
      apply AlgHom.ext
      intro f
      change f.val (L.geometricComponentClass D m
        ((1 : ComponentPointGroup.Points (L.geometricModelGroup D m)).left
          (closedPoint (AlgebraicClosure κ)))) =
        algebraMap κ (AlgebraicClosure κ) (L.invariantComponentCounit D m f)
      rw [invariantComponentCounit_coefficient, ← componentClassesEquiv_projection,
        map_one]
      rfl
    map_mul' p q := by
      apply AlgHom.ext
      intro f
      change f.val (L.geometricComponentClass D m
        ((p * q).left (closedPoint (AlgebraicClosure κ)))) =
        Algebra.TensorProduct.productMap (ev p) (ev q)
          (L.invariantComponentComultiplication D m f)
      rw [ComponentAffine.pairEvaluation (L.invariantComponentAlgebra D m).val
        (L.componentProductCoordinateMap D m)]
      · rw [invariantComponentComultiplication_coefficient, geometricPoint_class_mul]
      · intro b c c₁ c₂
        change L.componentProductScalarEquiv D m (1 ⊗ₜ[κ] (b ⊗ₜ[κ] c)) _ = _
        rw [componentProductScalarEquiv_tmul, one_mul]
        rfl }

/-- Every target point coordinate equals the geometric split comparison
followed by this field point. -/
theorem geometricComponentPointHom_coordinates (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (f : L.invariantComponentAlgebra D m) :
    letI := L.geometricGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    letI := L.geometricComponentRingAlgebra D m
    L.geometricComponentPointHom D m p f =
      L.geometricTensorPointCoordinates D m p (L.splitComponentCoordinateMap D m f.val) := by
  letI := L.geometricGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.geometricComponentRingAlgebra D m
  exact (L.geometricTensorPointCoordinates_component D m p f.val).symm

/-- Residue-group field tests inherit the component point hom
through same source pullbacks, without assuming a comparison operation diagram. -/
def residueFieldComponentPointHom (m : ℕ) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    ((AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)) ⟶
      L.componentResidueObject D m) →*
        (L.invariantComponentAlgebra D m →ₐ[κ] AlgebraicClosure κ) := by
  letI := L.componentResidueGroupObject D m
  letI := L.geometricGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  exact (L.geometricComponentPointHom D m).comp
    (L.residueFieldPointsMulEquiv D m).toMonoidHom

/-- Its entire coefficients are the same split coordinates evaluated at
that geometric lift. No identity of the descended κ scheme map is assumed. -/
theorem residueFieldComponentPointHom_coordinates (m : ℕ)
    (p : (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)) ⟶
      L.componentResidueObject D m) (f : L.invariantComponentAlgebra D m) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    letI := L.geometricComponentRingAlgebra D m
    L.residueFieldComponentPointHom D m p f =
      L.geometricTensorPointCoordinates D m (L.residueFieldPointsMulEquiv D m p)
        (L.splitComponentCoordinateMap D m f.val) := by
  letI := L.componentResidueGroupObject D m
  letI := L.geometricGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.geometricComponentRingAlgebra D m
  exact L.geometricComponentPointHom_coordinates D m _ f

/-- Same constructed scalar recovery supplies entire κ map detection for every
finite-type receiving algebra, with no reducedness or recovery certificate. -/
theorem invariantComponentMaps_ext (m : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [Algebra.FiniteType κ T]
    (f g : L.invariantComponentAlgebra D m →ₐ[κ] T)
    (h : ∀ φ : T →ₐ[κ] AlgebraicClosure κ, φ.comp f = φ.comp g) : f = g := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact ComponentGeometricPoint.descended_maps_ext (L.invariantScalarExtensionEquiv D m) f g h

end LocalDensityMass.BasedLattice
