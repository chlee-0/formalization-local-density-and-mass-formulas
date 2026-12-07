import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawPullback
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawFamily

/-! Pullback comparison with the residue-group isomorphism. -/
noncomputable section
open IsLocalRing CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i m : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "g" => Spec.map (CommRingCat.ofHom D.reduction)

/-- The inverse of the same group-transport Iso keeps the entire stage inclusion. -/
theorem componentResidueGroupIso_inv_stage :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    (L.componentResidueGroupIso D m).inv.left ≫
      pullback.fst (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom g =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra κ ((L.geometricDilatationStage D m).carrier ⊗[A] κ) := Algebra.TensorProduct.rightAlgebra
  change (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.commRight A κ (L.geometricDilatationStage D m).carrier).symm.toAlgHom.toRingHom) ≫
    (pullbackSpecIso A (L.geometricDilatationStage D m).carrier κ).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (L.geometricDilatationStage D m).carrier))) g =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom)
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  congr 1

/-- The same inverse retains the receiving scalar projection. -/
theorem componentResidueGroupIso_inv_scalar :
    (L.componentResidueGroupIso D m).inv.left ≫
      pullback.snd (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier).hom g =
        (L.componentResidueObject D m).hom := by
  exact (L.componentResidueGroupIso D m).inv.w

variable [IsAdicComplete (maximalIdeal A) A]

/-- The entire raw family agrees with the family on all stage coefficients. -/
theorem reflectionRawFamilyCoordinates_comp_includeRight :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      Algebra.TensorProduct.instAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((L.reflectionRawFamilyCoordinates D i m).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m) =
        (Algebra.TensorProduct.includeRight : R →ₐ[A] B).comp
          (L.reflectionFamilyAlgebraMap D m i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    Algebra.TensorProduct.instAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply AlgHom.ext
  intro r
  change L.reflectionRawFamilyCoordinates D i m ((1 : κ) ⊗ₜ[A] r) =
    (1 : κ) ⊗ₜ[A] (L.reflectionFamilyAlgebraMap D m i r)
  rw [L.reflectionRawFamilyCoordinates_tmul, map_one, one_mul]

/-- The whole raw family scheme map has the same stage projection. -/
theorem reflectionRawFamilyPoint_stage :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    (L.reflectionRawFamilyPoint D i m).left ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[A] B).toRingHom) ≫
        (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  change Spec.map (CommRingCat.ofHom (L.reflectionRawFamilyCoordinates D i m).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m).toRingHom) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[A] B).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (L.reflectionFamilyAlgebraMap D m i).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact AlgHom.congr_fun (L.reflectionRawFamilyCoordinates_comp_includeRight D i m) r

/-- The entire raw family is the base change of the same global family. -/
theorem reflectionRawFamilyPoint_pullback :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    (L.reflectionRawPullbackOverIso D i κ).hom ≫ L.reflectionRawFamilyPoint D i m =
      (Over.pullback g).map (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)) ≫
        (L.componentResidueGroupIso D m).hom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  let fR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A R))
  let fS : Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) ⟶
      Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap A (L.geometricDilatationStage D m).carrier))
  let raw : pullback fR g ⟶ Spec (CommRingCat.of B) :=
    (L.reflectionRawPullbackOverIso D i κ).hom.left
  let fam : Spec (CommRingCat.of B) ⟶
      Spec (CommRingCat.of (L.componentResidueRing D m)) :=
    (L.reflectionRawFamilyPoint D i m).left
  let original : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) :=
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left
  have original_w : original ≫ fS = fR :=
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).w
  let baseChanged : pullback fR g ⟶ pullback fS g :=
    pullback.lift (pullback.fst fR g ≫ original) (pullback.snd fR g)
      (by rw [Category.assoc, original_w]; exact pullback.condition)
  let E : pullback fS g ≅ Spec (CommRingCat.of (L.componentResidueRing D m)) :=
    (Over.forget (Spec (CommRingCat.of κ))).mapIso (L.componentResidueGroupIso D m)
  have raw_stage : raw ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R →ₐ[A] B).toRingHom) =
      pullback.fst fR g :=
    L.reflectionRawPullbackIso_hom_reflection D i κ
  have raw_scalar : raw ≫ Spec.map (CommRingCat.ofHom (algebraMap κ B)) =
      pullback.snd fR g :=
    L.reflectionRawPullbackIso_hom_scalar D i κ
  have fam_stage : fam ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
        L.componentResidueRing D m).toRingHom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[A] B).toRingHom) ≫
        original :=
    L.reflectionRawFamilyPoint_stage D i m
  have fam_scalar : fam ≫ Spec.map (CommRingCat.ofHom
      (algebraMap κ (L.componentResidueRing D m))) =
      Spec.map (CommRingCat.ofHom (algebraMap κ B)) :=
    (L.reflectionRawFamilyPoint D i m).w
  have E_stage : E.inv ≫ pullback.fst fS g = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
        L.componentResidueRing D m).toRingHom) :=
    L.componentResidueGroupIso_inv_stage D m
  have E_scalar : E.inv ≫ pullback.snd fS g =
      Spec.map (CommRingCat.ofHom (algebraMap κ (L.componentResidueRing D m))) :=
    L.componentResidueGroupIso_inv_scalar D m
  apply Over.OverMorphism.ext
  change raw ≫ fam = baseChanged ≫ E.hom
  apply (cancel_mono E.inv).mp
  conv_rhs => rw [Category.assoc, E.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [E_stage, fam_stage, ← Category.assoc, raw_stage]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc]
    rw [E_scalar, fam_scalar, raw_scalar]
    exact (pullback.lift_snd _ _ _).symm

end LocalDensityMass.BasedLattice
