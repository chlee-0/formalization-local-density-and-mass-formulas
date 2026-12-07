import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSchemeBasic
import LocalDensityMass.Foundations.FlatDescent.TensorFixedScalarDescent
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic

/-! Residue-ring recovery and descended component coordinates.
The ring is the κ tensor_A retained stage carrier. No residue model. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- True scalar extension comparison to same right tensor source ring. -/
def residueTensorEquiv (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI := L.geometricComponentRingAlgebra D m
    AlgebraicClosure κ ⊗[κ] L.componentResidueRing D m ≃ₐ[AlgebraicClosure κ]
      L.geometricComponentRing D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : Module A (AlgebraicClosure κ) := Algebra.toModule
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI : Algebra κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) :=
    Algebra.TensorProduct.leftAlgebra
  letI : SMul κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toSMul
  letI : Module κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toModule
  exact (Algebra.TensorProduct.cancelBaseChange A κ (AlgebraicClosure κ)
    (AlgebraicClosure κ) (L.geometricDilatationStage D m).carrier).trans
      (Algebra.TensorProduct.commRight A (AlgebraicClosure κ)
        (L.geometricDilatationStage D m).carrier)

/-- ALL literal integral and residue coefficients are retained by the comparison. -/
theorem residueTensorEquiv_tmul (m : ℕ) (a : AlgebraicClosure κ) (k : κ)
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : Module A (AlgebraicClosure κ) := Algebra.toModule
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    L.residueTensorEquiv D m (a ⊗ₜ[κ] (k ⊗ₜ[A] r)) =
      r ⊗ₜ[A] ((algebraMap κ (AlgebraicClosure κ) k) * a) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : Module A (AlgebraicClosure κ) := Algebra.toModule
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI : Algebra κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) :=
    Algebra.TensorProduct.leftAlgebra
  letI : SMul κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toSMul
  letI : Module κ (κ ⊗[A] (L.geometricDilatationStage D m).carrier) := Algebra.toModule
  change (Algebra.TensorProduct.commRight A (AlgebraicClosure κ)
    (L.geometricDilatationStage D m).carrier)
      ((Algebra.TensorProduct.cancelBaseChange A κ (AlgebraicClosure κ)
        (AlgebraicClosure κ) (L.geometricDilatationStage D m).carrier)
          (a ⊗ₜ[κ] (k ⊗ₜ[A] r))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]
  rfl

/-- Entire scalar naturality with same tensor automorphism. -/
theorem residueTensorEquiv_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (z : AlgebraicClosure κ ⊗[κ] L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    L.componentTensorScalarEquiv D m σ (L.residueTensorEquiv D m z) =
      L.residueTensorEquiv D m (TensorFixedScalar.scalarEquiv σ z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : Module A (AlgebraicClosure κ) := Algebra.toModule
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  let e := L.residueTensorEquiv D m
  let u := L.componentTensorScalarEquiv D m σ
  let v := TensorFixedScalar.scalarEquiv (S := L.componentResidueRing D m) σ
  have hadd (x y : AlgebraicClosure κ ⊗[κ] L.componentResidueRing D m)
      (hx : u (e x) = e (v x)) (hy : u (e y) = e (v y)) :
      u (e (x + y)) = e (v (x + y)) := by
    have hl : u (e (x + y)) = u (e x) + u (e y) :=
      (congrArg u (map_add e x y)).trans (map_add u (e x) (e y))
    have hr : e (v (x + y)) = e (v x) + e (v y) :=
      (congrArg e (map_add v x y)).trans (map_add e (v x) (v y))
    exact hl.trans ((congrArg₂ (· + ·) hx hy).trans hr.symm)
  change u (e z) = e (v z)
  induction z using TensorProduct.inductionOn with
  | tmul a s =>
    induction s using TensorProduct.inductionOn with
    | tmul k r =>
      have hp : e (a ⊗ₜ[κ] (k ⊗ₜ[A] r)) =
          r ⊗ₜ[A] ((algebraMap κ (AlgebraicClosure κ) k) * a) :=
        L.residueTensorEquiv_tmul D m a k r
      have hu : u (r ⊗ₜ[A] ((algebraMap κ (AlgebraicClosure κ) k) * a)) =
          r ⊗ₜ[A] σ ((algebraMap κ (AlgebraicClosure κ) k) * a) :=
        L.componentTensorScalarEquiv_tmul D m σ r _
      have hv : v (a ⊗ₜ[κ] (k ⊗ₜ[A] r)) = σ a ⊗ₜ[κ] (k ⊗ₜ[A] r) :=
        TensorFixedScalar.scalarEquiv_tmul σ a (k ⊗ₜ[A] r)
      have he : e (σ a ⊗ₜ[κ] (k ⊗ₜ[A] r)) =
          r ⊗ₜ[A] ((algebraMap κ (AlgebraicClosure κ) k) * σ a) :=
        L.residueTensorEquiv_tmul D m (σ a) k r
      have hk : σ ((algebraMap κ (AlgebraicClosure κ) k) * a) =
          (algebraMap κ (AlgebraicClosure κ) k) * σ a := by
        rw [map_mul, σ.commutes]
      exact ((congrArg u hp).trans hu).trans
        ((congrArg (fun x => r ⊗ₜ[A] x) hk).trans ((congrArg e hv).trans he).symm)
    | add s t hs ht =>
      exact (congrArg (fun z => u (e z)) (TensorProduct.tmul_add a s t)).trans
        ((hadd (a ⊗ₜ[κ] s) (a ⊗ₜ[κ] t) hs ht).trans
          (congrArg (fun z => e (v z)) (TensorProduct.tmul_add a s t)).symm)
  | add x y hx hy =>
    exact hadd x y hx hy

/-- Residue inclusion into same tensor coordinates. -/
def residueCoordinateInclusion (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    L.componentResidueRing D m →ₐ[κ] L.geometricComponentRing D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRing_kappaTower D m
  exact (L.residueTensorEquiv D m).toAlgHom.restrictScalars κ |>.comp
    (Algebra.TensorProduct.includeRight (R := κ) (A := AlgebraicClosure κ))

/-- All residue inclusion values are the tensor comparison values. -/
theorem residueCoordinateInclusion_apply (m : ℕ) (s : L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    L.residueCoordinateInclusion D m s = L.residueTensorEquiv D m (1 ⊗ₜ[κ] s) := rfl

/-- Entire residue-coordinate inclusion is injective. -/
theorem residueCoordinateInclusion_injective (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    Function.Injective (L.residueCoordinateInclusion D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  exact (L.residueTensorEquiv D m).injective.comp TensorFixedScalar.includeRight_injective

/-- Every residue coordinate is fixed by same scalar family. -/
theorem residueCoordinateInclusion_fixed (m : ℕ) (s : L.componentResidueRing D m) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    L.residueCoordinateInclusion D m s ∈ L.invariantGeometricAlgebra D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  intro σ
  change L.componentTensorScalarEquiv D m σ
    (L.residueTensorEquiv D m (1 ⊗ₜ[κ] s)) = _
  have h := L.residueTensorEquiv_scalar D m σ (1 ⊗ₜ[κ] s)
  have hv : TensorFixedScalar.scalarEquiv σ (1 ⊗ₜ[κ] s) = 1 ⊗ₜ[κ] s := by
    exact (TensorFixedScalar.scalarEquiv_tmul σ 1 s).trans
      (congrArg (fun a => a ⊗ₜ[κ] s) (map_one σ))
  exact h.trans (congrArg (L.residueTensorEquiv D m) hv)

/-- κ-algebra map to same invariant tensor algebra. -/
def residueInvariantMap (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    L.componentResidueRing D m →ₐ[κ] L.invariantGeometricAlgebra D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  exact {
    toFun s := ⟨L.residueCoordinateInclusion D m s,
      L.residueCoordinateInclusion_fixed D m s⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun s t => Subtype.ext (map_add _ s t)
    map_mul' := fun s t => Subtype.ext (map_mul _ s t)
    commutes' := fun a => Subtype.ext (AlgHom.commutes _ a) }

/-- Entire residue-to-source-invariant map is bijective. -/
theorem residueInvariantMap_bijective (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    Function.Bijective (L.residueInvariantMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  constructor
  · intro s t h
    exact L.residueCoordinateInclusion_injective D m (congrArg Subtype.val h)
  · intro z
    let e := L.residueTensorEquiv D m
    have hfix (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
        TensorFixedScalar.scalarEquiv σ (e.symm z.val) = e.symm z.val := by
      apply e.injective
      have h := L.residueTensorEquiv_scalar D m σ (e.symm z.val)
      have he : e (e.symm z.val) = z.val := e.apply_symm_apply z.val
      exact (h.symm.trans (congrArg (L.componentTensorScalarEquiv D m σ) he)).trans
        ((z.property σ).trans he.symm)
    obtain ⟨s, hs⟩ := TensorFixedScalar.fixed_tensor_exists (e.symm z.val) hfix
    refine ⟨s, Subtype.ext ?_⟩
    change e (1 ⊗ₜ[κ] s) = z.val
    exact (congrArg e hs).trans (e.apply_symm_apply z.val)

/-- True residue algebra equivalence with same tensor invariants. -/
def residueInvariantEquiv (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    L.componentResidueRing D m ≃ₐ[κ] L.invariantGeometricAlgebra D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  exact AlgEquiv.ofBijective (L.residueInvariantMap D m)
    (L.residueInvariantMap_bijective D m)

/-- Entire source invariant coordinate map descends to the residue ring. -/
def residueComponentCoordinateMap (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    L.invariantComponentAlgebra D m →ₐ[κ] L.componentResidueRing D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  exact (L.residueInvariantEquiv D m).symm.toAlgHom.comp
    (L.invariantComponentCoordinateMap D m)

/-- Every descended coordinate becomes the same geometric coefficient. -/
theorem residueComponentCoordinateMap_geometric (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    L.residueCoordinateInclusion D m (L.residueComponentCoordinateMap D m f) =
      L.splitComponentCoordinateMapKappa D m f.val := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  have h := (L.residueInvariantEquiv D m).apply_symm_apply
    (L.invariantComponentCoordinateMap D m f)
  exact congrArg Subtype.val h

/-- Entire descended κ-coordinate map is injective, reflecting coordinates. -/
theorem residueComponentCoordinateMap_injective (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    Function.Injective (L.residueComponentCoordinateMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  exact (L.residueInvariantEquiv D m).symm.injective.comp
    (L.invariantComponentCoordinateMap_injective D m)

/-- K-scalar extension of the descended κ-coordinate map. -/
def residueComponentBaseChangeMap (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      AlgebraicClosure κ ⊗[κ] L.componentResidueRing D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  exact Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure κ) (AlgebraicClosure κ))
    (L.residueComponentCoordinateMap D m)

/-- Entire base-change square equals same split geometric coordinate comparison. -/
theorem residueComponentBaseChangeMap_square (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingAlgebra D m
    (L.residueTensorEquiv D m).toAlgHom.comp (L.residueComponentBaseChangeMap D m) =
      (L.splitComponentCoordinateMap D m).comp (L.invariantScalarExtensionMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRing_kappaTower D m
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a f =>
    change L.residueTensorEquiv D m
      (a ⊗ₜ[κ] L.residueComponentCoordinateMap D m f) =
        L.splitComponentCoordinateMap D m
          (L.invariantScalarExtensionMap D m (a ⊗ₜ[κ] f))
    have h (s : L.componentResidueRing D m) :
        L.residueTensorEquiv D m (a ⊗ₜ[κ] s) =
          a • L.residueCoordinateInclusion D m s := by
      have hp : a ⊗ₜ[κ] s = a • (1 ⊗ₜ[κ] s) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hp, map_smul]
      rfl
    rw [h, residueComponentCoordinateMap_geometric]
    have hp : L.invariantScalarExtensionMap D m (a ⊗ₜ[κ] f) = a • f.val := by
      funext c; exact L.invariantScalarExtensionMap_tmul D m a f c
    rw [hp, map_smul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Descended source-to-invariant-target comparison over κ. -/
def residueComponentSchemeMap (m : ℕ) :
    L.componentResidueScheme D m ⟶ L.invariantComponentScheme D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  exact Spec.map (CommRingCat.ofHom (L.residueComponentCoordinateMap D m).toRingHom)

/-- Entire κ-structure diagram is retained. -/
theorem residueComponentSchemeMap_structure (m : ℕ) :
    L.residueComponentSchemeMap D m ≫ L.invariantComponentProjection D m =
      L.componentResidueProjection D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  have h : (L.residueComponentCoordinateMap D m).toRingHom.comp
      (algebraMap κ (L.invariantComponentAlgebra D m)) =
      algebraMap κ (L.componentResidueRing D m) := by
    apply RingHom.ext; intro a
    exact (L.residueComponentCoordinateMap D m).commutes a
  change Spec.map (CommRingCat.ofHom (L.residueComponentCoordinateMap D m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap κ (L.invariantComponentAlgebra D m))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

/-- Comparison as a morphism over the same κ. -/
def residueComponentMapOver (m : ℕ) :
    Over.mk (L.componentResidueProjection D m) ⟶
      Over.mk (L.invariantComponentProjection D m) :=
  Over.homMk (L.residueComponentSchemeMap D m)
    (L.residueComponentSchemeMap_structure D m)

/-- Geometric pullback of the residue scheme. -/
def componentResidueGeometricScheme (m : ℕ) : Scheme :=
  Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))))
    (L.componentResidueProjection D m)

/-- True geometric fibre comparison, via same entire tensor equivalence. -/
def residueGeometricIso (m : ℕ) :
    L.geometricFiber D m ≅ L.componentResidueGeometricScheme D m := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  exact (L.geometricComponentSpecIso D m).trans
    ((Scheme.Spec.mapIso (L.residueTensorEquiv D m).toRingEquiv.toCommRingCatIso.op).trans
      (pullbackSpecIso κ (AlgebraicClosure κ) (L.componentResidueRing D m)).symm)

/-- Both comparison projections retain the entire K field structure. -/
theorem residueGeometricIso_fst (m : ℕ) :
    (L.residueGeometricIso D m).hom ≫ Limits.pullback.fst _ _ =
      (L.geometricModelGroup D m).hom := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingAlgebra D m
  have h : (L.residueTensorEquiv D m).toRingHom.comp
      (algebraMap (AlgebraicClosure κ)
        (AlgebraicClosure κ ⊗[κ] L.componentResidueRing D m)) =
      algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
    apply RingHom.ext; intro a
    exact (L.residueTensorEquiv D m).commutes a
  let R := L.componentResidueRing D m
  let e := L.residueTensorEquiv D m
  let er : CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) ⟶
      CommRingCat.of (L.geometricComponentRing D m) := CommRingCat.ofHom e.toRingHom
  let a := Spec.map er
  let i := pullbackSpecIso κ (AlgebraicClosure κ) R
  let c := (L.geometricComponentSpecIso D m).hom
  let p := Limits.pullback.fst (Spec.map (CommRingCat.ofHom
    (algebraMap κ (AlgebraicClosure κ)))) (L.componentResidueProjection D m)
  let ir : CommRingCat.of (AlgebraicClosure κ) ⟶ CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) :=
    CommRingCat.ofHom (algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] R))
  let b := Spec.map (CommRingCat.ofHom
    (algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m)))
  have hr : ir ≫ er = CommRingCat.ofHom
      (algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m)) :=
    congrArg CommRingCat.ofHom h
  have hi : i.inv ≫ p = Spec.map ir :=
    pullbackSpecIso_inv_fst κ (AlgebraicClosure κ) R
  have ha : a ≫ Spec.map ir = b :=
    (Spec.map_comp ir er).symm.trans (congrArg (fun f => Spec.map f) hr)
  have hp : (a ≫ i.inv) ≫ p = b :=
    (Category.assoc a i.inv p).trans ((congrArg (fun f => a ≫ f) hi).trans ha)
  have hc : (c ≫ (a ≫ i.inv)) ≫ p = c ≫ b :=
    (Category.assoc c (a ≫ i.inv) p).trans (congrArg (fun f => c ≫ f) hp)
  have hb : c ≫ b = (L.geometricModelGroup D m).hom :=
    pullbackSpecIso_hom_snd A (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
  exact hc.trans hb

/-- Entire second projection retains every residue coordinate. -/
theorem residueGeometricIso_snd (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    (L.residueGeometricIso D m).hom ≫ Limits.pullback.snd _ _ =
      (L.geometricComponentSpecIso D m).hom ≫
        Spec.map (CommRingCat.ofHom (L.residueCoordinateInclusion D m).toRingHom) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  let R := L.componentResidueRing D m
  let e := L.residueTensorEquiv D m
  let er : CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) ⟶
      CommRingCat.of (L.geometricComponentRing D m) := CommRingCat.ofHom e.toRingHom
  let a := Spec.map er
  let i := pullbackSpecIso κ (AlgebraicClosure κ) R
  let c := (L.geometricComponentSpecIso D m).hom
  let p := Limits.pullback.snd (Spec.map (CommRingCat.ofHom
    (algebraMap κ (AlgebraicClosure κ)))) (L.componentResidueProjection D m)
  let ir : CommRingCat.of R ⟶ CommRingCat.of (AlgebraicClosure κ ⊗[κ] R) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := κ) (A := AlgebraicClosure κ) (B := R)).toRingHom
  let b := Spec.map (CommRingCat.ofHom (L.residueCoordinateInclusion D m).toRingHom)
  have hr : ir ≫ er = CommRingCat.ofHom
      (L.residueCoordinateInclusion D m).toRingHom := rfl
  have hi : i.inv ≫ p = Spec.map ir :=
    pullbackSpecIso_inv_snd κ (AlgebraicClosure κ) R
  have ha : a ≫ Spec.map ir = b :=
    (Spec.map_comp ir er).symm.trans (congrArg (fun f => Spec.map f) hr)
  have hp : (a ≫ i.inv) ≫ p = b :=
    (Category.assoc a i.inv p).trans ((congrArg (fun f => a ≫ f) hi).trans ha)
  have hc : (c ≫ (a ≫ i.inv)) ≫ p = c ≫ b :=
    (Category.assoc c (a ≫ i.inv) p).trans (congrArg (fun f => c ≫ f) hp)
  exact hc

/-- Geometric pullback map of the descended comparison. -/
def residueComponentGeometricMap (m : ℕ) :
    L.componentResidueGeometricScheme D m ⟶ L.invariantComponentGeometricScheme D m :=
  Limits.pullback.map _ _ _ _ (𝟙 _) (L.residueComponentSchemeMap D m) (𝟙 _)
    (by simp) (by simpa using (L.residueComponentSchemeMap_structure D m).symm)

/-- Entire descended geometric comparison is same retained split map. -/
theorem residueComponentGeometricMap_square (m : ℕ) :
    (L.residueGeometricIso D m).hom ≫ L.residueComponentGeometricMap D m =
      L.splitComponentSchemeMap D m ≫ (L.invariantTargetGeometricIso D m).hom := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRingAlgebra D m
  let a := (L.residueGeometricIso D m).hom
  let b := (L.invariantTargetGeometricIso D m).hom
  let g := L.residueComponentGeometricMap D m
  let s := L.splitComponentSchemeMap D m
  let f := Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ)))
  let ps₁ := Limits.pullback.fst f (L.componentResidueProjection D m)
  let ps₂ := Limits.pullback.snd f (L.componentResidueProjection D m)
  let pt₁ := Limits.pullback.fst f (L.invariantComponentProjection D m)
  let pt₂ := Limits.pullback.snd f (L.invariantComponentProjection D m)
  let q := L.residueComponentSchemeMap D m
  have hg₁ : g ≫ pt₁ = ps₁ := by
    exact (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hg₂ : g ≫ pt₂ = ps₂ ≫ q := by
    change (L.residueComponentGeometricMap D m) ≫ pt₂ = ps₂ ≫ q
    exact Limits.pullback.lift_snd _ _ _
  have ha₁ : a ≫ ps₁ = (L.geometricModelGroup D m).hom :=
    L.residueGeometricIso_fst D m
  have hb₁ : b ≫ pt₁ = L.splitComponentProjection D m :=
    L.invariantTargetGeometricIso_fst D m
  have hs₁ : s ≫ L.splitComponentProjection D m =
      (L.geometricModelGroup D m).hom := L.splitComponentSchemeMap_structure D m
  have h₁ : (a ≫ g) ≫ pt₁ = (s ≫ b) ≫ pt₁ :=
    ((Category.assoc a g pt₁).trans ((congrArg (fun v => a ≫ v) hg₁).trans ha₁)).trans
      ((Category.assoc s b pt₁).trans ((congrArg (fun v => s ≫ v) hb₁).trans hs₁)).symm
  let c := (L.geometricComponentSpecIso D m).hom
  let ir := CommRingCat.ofHom (L.residueCoordinateInclusion D m).toRingHom
  let qr := CommRingCat.ofHom (L.residueComponentCoordinateMap D m).toRingHom
  let sr := CommRingCat.ofHom (L.splitComponentCoordinateMap D m).toRingHom
  let vr := CommRingCat.ofHom (L.invariantComponentAlgebra D m).val.toRingHom
  have h : (L.residueCoordinateInclusion D m).toRingHom.comp
      (L.residueComponentCoordinateMap D m).toRingHom =
      (L.splitComponentCoordinateMap D m).toRingHom.comp
        (L.invariantComponentAlgebra D m).val.toRingHom := by
    apply RingHom.ext
    intro v
    exact L.residueComponentCoordinateMap_geometric D m v
  have hr : qr ≫ ir = vr ≫ sr := congrArg CommRingCat.ofHom h
  have hm : Spec.map ir ≫ Spec.map qr = Spec.map sr ≫ Spec.map vr :=
    (Spec.map_comp qr ir).symm.trans
      ((congrArg (fun v => Spec.map v) hr).trans (Spec.map_comp vr sr))
  have ha₂ : a ≫ ps₂ = c ≫ Spec.map ir := L.residueGeometricIso_snd D m
  have hb₂ : b ≫ pt₂ = Spec.map vr := L.invariantTargetGeometricIso_snd D m
  have hl : (a ≫ g) ≫ pt₂ = c ≫ (Spec.map ir ≫ Spec.map qr) :=
    (Category.assoc a g pt₂).trans
      ((congrArg (fun v => a ≫ v) hg₂).trans
        ((Category.assoc a ps₂ q).symm.trans
          ((congrArg (fun v => v ≫ q) ha₂).trans (Category.assoc c (Spec.map ir) q))))
  have hh : (s ≫ b) ≫ pt₂ = c ≫ (Spec.map sr ≫ Spec.map vr) :=
    (Category.assoc s b pt₂).trans
      ((congrArg (fun v => s ≫ v) hb₂).trans (Category.assoc c (Spec.map sr) (Spec.map vr)))
  exact Limits.pullback.hom_ext h₁ (hl.trans ((congrArg (fun v => c ≫ v) hm).trans hh.symm))

/-- Geometric descended comparison is surjective via same retained split map. -/
theorem residueComponentGeometricMap_surjective (m : ℕ) :
    Surjective (L.residueComponentGeometricMap D m) := by
  letI : Surjective (L.splitComponentSchemeMap D m) :=
    ⟨L.splitComponentSchemeMap_surjective D m⟩
  haveI : Surjective ((L.residueGeometricIso D m).hom ≫
      L.residueComponentGeometricMap D m) := by
    rw [residueComponentGeometricMap_square]
    infer_instance
  exact Surjective.of_comp ((L.residueGeometricIso D m).hom)
    (L.residueComponentGeometricMap D m)

/-- Entire κ comparison is surjective, reflected from geometric recovery and the field pullback projection. -/
theorem residueComponentSchemeMap_surjective (m : ℕ) :
    Surjective (L.residueComponentSchemeMap D m) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ)))
  let g := L.residueComponentGeometricMap D m
  let q := L.residueComponentSchemeMap D m
  let pt := Limits.pullback.snd f (L.invariantComponentProjection D m)
  let ps := Limits.pullback.snd f (L.componentResidueProjection D m)
  haveI : Surjective f := ⟨fun x => ⟨closedPoint (AlgebraicClosure κ), Subsingleton.elim _ _⟩⟩
  haveI : Surjective pt := by
    dsimp only [pt]
    infer_instance
  letI : Surjective g := L.residueComponentGeometricMap_surjective D m
  have h : g ≫ pt = ps ≫ q := Limits.pullback.lift_snd _ _ _
  have hg : Surjective (g ≫ pt) := ⟨pt.surjective.comp g.surjective⟩
  letI : Surjective (ps ≫ q) := h ▸ hg
  exact Surjective.of_comp ps q

/-- Flatness of same descended coordinate map, derived from the finite reduced invariant algebra and semisimple lifting. -/
theorem residueComponentCoordinateMap_flat (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    (L.residueComponentCoordinateMap D m).toRingHom.Flat := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI := L.invariantComponentAlgebra_finiteDimensional D m
  letI := L.invariantComponentAlgebra_isReduced D m
  letI : IsArtinianRing (L.invariantComponentAlgebra D m) :=
    IsArtinianRing.of_finite κ _
  letI := IsArtinianRing.isSemisimpleRing_of_isReduced (L.invariantComponentAlgebra D m)
  letI : Algebra (L.invariantComponentAlgebra D m)
      (L.componentResidueRing D m) := (L.residueComponentCoordinateMap D m).toAlgebra
  exact TensorFixedScalar.semisimple_flat

/-- Flatness of κ-scheme comparison. -/
theorem residueComponentSchemeMap_flat (m : ℕ) :
    Flat (L.residueComponentSchemeMap D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  change Flat (Spec.map (CommRingCat.ofHom (L.residueComponentCoordinateMap D m).toRingHom))
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (L.residueComponentCoordinateMap_flat D m)

/-- Faithful flatness of the descended coordinate algebra follows
from proved flatness and surjectivity on all prime ideals. -/
theorem residueComponentCoordinateMap_faithfullyFlat (m : ℕ) :
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.invariantComponentAlgebra D m)
      (L.componentResidueRing D m) := (L.residueComponentCoordinateMap D m).toAlgebra
    Module.FaithfullyFlat (L.invariantComponentAlgebra D m)
      (L.componentResidueRing D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.invariantComponentAlgebra D m)
      (L.componentResidueRing D m) := (L.residueComponentCoordinateMap D m).toAlgebra
  letI : Module.Flat (L.invariantComponentAlgebra D m)
      (L.componentResidueRing D m) := L.residueComponentCoordinateMap_flat D m
  letI := L.residueComponentSchemeMap_surjective D m
  exact Module.FaithfullyFlat.of_comap_surjective
    (L.residueComponentSchemeMap D m).surjective

end LocalDensityMass.BasedLattice
