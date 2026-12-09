import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueTestCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentPointHom

/-! Residue comparison agrees with the retained geometric point
hom on every field test and every coordinate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- The geometric field lift retains the entire residue carrier projection. -/
theorem residueFieldPoints_firstProjection (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.residueFieldPointsMulEquiv D m p).left ≫
      pullback.fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (geometricResidueMap (A := A) D) =
      p.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
          L.componentResidueRing D m).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  have h := ScalarFiber.residueTestPointsMulEquiv_fst
    (Spec.map (CommRingCat.ofHom D.reduction)) (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))
    (L.componentResidueObject D m) (L.componentResidueGroupIso D m)
    (residueFieldTestIso (A := A) D) p
  change (L.residueFieldPointsMulEquiv D m p).left ≫ _ =
    (𝟙 (Spec (.of (AlgebraicClosure κ)))) ≫ p.left ≫
      (ComponentAffine.residueTensorIso (A := A) (k := κ)
        (R := (L.geometricDilatationStage D m).carrier)).inv.left ≫ _ at h
  rw [Category.id_comp] at h
  change _ = p.left ≫ (ComponentAffine.residueTensorIso (A := A) (k := κ)
    (R := (L.geometricDilatationStage D m).carrier)).inv.left ≫
      pullback.fst _ (Spec.map (CommRingCat.ofHom (algebraMap A κ))) at h
  exact h.trans (congrArg (fun f => p.left ≫ f)
    (ComponentAffine.residueTensorIso_inv_fst (A := A) (k := κ)
      (R := (L.geometricDilatationStage D m).carrier)))

/-- All geometric tensor coefficients retain A-point values. -/
theorem geometricTensorPointCoordinates_tmul (m : ℕ)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (r : (L.geometricDilatationStage D m).carrier) (a : AlgebraicClosure κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.geometricComponentRingAlgebra D m
    L.geometricTensorPointCoordinates D m p (r ⊗ₜ[A] a) =
      L.geometricPointCoordinates D m p r * a := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  exact ComponentAffine.tensorPoint_tmul p r a

/-- Every carrier value of the field lift is its residue test value. -/
theorem residueFieldPoints_carrier (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.componentResidueObject D m) (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.componentResidueRingAlgebra D m
    L.geometricPointCoordinates D m (L.residueFieldPointsMulEquiv D m p) r =
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) p (1 ⊗ₜ[A] r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.componentResidueRingAlgebra D m
  let φ := AffineEtaleReduction.coordinates (L.componentResidueRing D m) p
  let ψ := L.geometricPointCoordinates D m (L.residueFieldPointsMulEquiv D m p)
  have h : Spec.map (CommRingCat.ofHom ψ.toRingHom) =
      Spec.map (CommRingCat.ofHom
        (φ.toRingHom.comp (Algebra.TensorProduct.includeRight :
          (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage _) = Spec.map (Spec.preimage p.left) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)
    let q := ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
      (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
      (L.residueFieldPointsMulEquiv D m p)
    let i := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
        L.componentResidueRing D m).toRingHom)
    have hq : Spec.map (Spec.preimage q.left) = q.left := Spec.map_preimage q.left
    have hp : Spec.map (Spec.preimage p.left) = p.left := Spec.map_preimage p.left
    have hf : q.left = p.left ≫ i := L.residueFieldPoints_firstProjection D m p
    exact hq.trans (hf.trans (congrArg (fun f => f ≫ i) hp.symm))
  exact congrArg (fun f : CommRingCat.of (L.geometricDilatationStage D m).carrier ⟶
    CommRingCat.of (AlgebraicClosure κ) => f r) (Spec.map_injective h)

/-- The entire residue inclusion is evaluated by its same field test. -/
theorem residueFieldPoints_inclusion (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.componentResidueObject D m) (s : L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    L.geometricTensorPointCoordinates D m (L.residueFieldPointsMulEquiv D m p)
      (L.residueCoordinateInclusion D m s) =
        AffineEtaleReduction.coordinates (L.componentResidueRing D m) p s := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  let φ := AffineEtaleReduction.coordinates (L.componentResidueRing D m) p
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k r =>
    rw [residueCoordinateInclusion_apply, residueTensorEquiv_tmul,
      geometricTensorPointCoordinates_tmul, residueFieldPoints_carrier]
    have ht : k ⊗ₜ[A] r = algebraMap κ (L.componentResidueRing D m) k * (1 ⊗ₜ[A] r) := by
      change k ⊗ₜ[A] r = (k ⊗ₜ[A] 1) * (1 ⊗ₜ[A] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change φ (1 ⊗ₜ[A] r) * ((algebraMap κ (AlgebraicClosure κ) k) * 1) = φ (k ⊗ₜ[A] r)
    rw [ht, map_mul, φ.commutes, mul_one, mul_comm]

/-- Entire field-test comparison coordinates equal the constructed point
hom. This is proved from projections and the old θ square. -/
theorem residueFieldComponentPointHom_comparison (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.componentResidueObject D m) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    letI := L.componentResidueRingAlgebra D m
    L.residueFieldComponentPointHom D m p =
      (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p).comp
        (L.residueComponentCoordinateMap D m) := by
  letI := L.componentResidueGroupObject D m
  letI := L.geometricGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.componentResidueRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  apply AlgHom.ext
  intro f
  rw [residueFieldComponentPointHom_coordinates]
  change L.geometricTensorPointCoordinates D m (L.residueFieldPointsMulEquiv D m p)
    (L.splitComponentCoordinateMapKappa D m f.val) = _
  rw [← residueComponentCoordinateMap_geometric, residueFieldPoints_inclusion]
  rfl

/-- The same κ scheme comparison has those entire multiplicative field
coordinates. No operation diagram is supplied or substituted. -/
theorem residueComponentGroupMap_fieldCoordinates (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.componentResidueObject D m) :
    letI := L.componentResidueGroupObject D m
    letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
    AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
      (p ≫ L.residueComponentGroupMap D m) =
        L.residueFieldComponentPointHom D m p := by
  letI := L.componentResidueGroupObject D m
  letI := L.componentAlgebraPointGroup D m (AlgebraicClosure κ)
  letI := L.componentResidueRingAlgebra D m
  rw [residueFieldComponentPointHom_comparison]
  change AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
    (p ≫ AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) = _
  exact ComponentAffine.coordinates_postcompose p (L.residueComponentCoordinateMap D m)

end LocalDensityMass.BasedLattice
