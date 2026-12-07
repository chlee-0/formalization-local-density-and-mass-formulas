import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceivingFamily

/-! Evaluation and left-centering of the same reflection family.
Arbitrary receiving rings retain nilpotents. No tangent or smoothness claim. -/
noncomputable section
open IsLocalRing CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i m : ℕ)
  (T : Type u) [CommRing T] [Algebra κ T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "C" => L.componentResidueRing D m
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap κ T))

/-- The universal reduced family evaluated at an arbitrary receiving parameter. -/
def reflectionReceivingEvaluation
    (η₀ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AffineEtaleReduction.affineMap η₀ ≫ L.reflectionReducedFamilyPoint D m i

/-- Whole evaluation is the same residue reflection point, on every coefficient. -/
theorem reflectionReceivingEvaluation_eq_comp
    (η₀ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    L.reflectionReceivingEvaluation D i m T η₀ =
      L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i)
        (L.reflectionUnitReceivingParameter D i η₀) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change AffineEtaleReduction.affineMap η₀ ≫
    AffineEtaleReduction.affineMap (L.reflectionReducedFamilyCoordinates D m i) = _
  rw [← AffineEtaleReduction.affineMap_comp,
    L.reflectionReducedFamilyCoordinates_receiving D m i η₀]
  exact (L.reflectionResidueFamilyPoint_coordinates (D := D) (m := m) (i := i)
    (L.reflectionUnitReceivingParameter D i η₀)).symm

/-- Evaluation uses the receiving family and its entire first projection. -/
theorem reflectionReceivingEvaluation_receiving
    (η₀ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let b := Spec.map (CommRingCat.ofHom (algebraMap κ Bred))
    let p := (AffineEtaleReduction.affineMap η₀).left
    let parameterSection := pullback.lift p (𝟙 (Spec (CommRingCat.of T)))
      ((AffineEtaleReduction.affineMap η₀).w.trans (Category.id_comp g).symm)
    parameterSection ≫ (L.reflectionReceivingFamilyPoint D i m T).left ≫
      pullback.fst (L.componentResidueObject D m).hom g =
        (L.reflectionReceivingEvaluation D i m T η₀).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : Spec (CommRingCat.of Bred) ⟶ Spec (CommRingCat.of κ) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Bred))
  let c : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of κ) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ C))
  let p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of Bred) :=
    (AffineEtaleReduction.affineMap η₀).left
  let parameterSection : Spec (CommRingCat.of T) ⟶ pullback b g :=
    pullback.lift p (𝟙 _) ((AffineEtaleReduction.affineMap η₀).w.trans (Category.id_comp g).symm)
  let fam := (L.reflectionReducedFamilyPoint D m i).left
  let famT : pullback b g ⟶ pullback c g :=
    (L.reflectionReceivingFamilyPoint D i m T).left
  have hf : famT ≫ pullback.fst c g = pullback.fst b g ≫ fam := by
    exact pullback.lift_fst _ _ _
  have hs : parameterSection ≫ pullback.fst b g = p := by
    exact pullback.lift_fst _ _ _
  change parameterSection ≫ famT ≫ pullback.fst c g = p ≫ fam
  calc
    _ = parameterSection ≫ (pullback.fst b g ≫ fam) := congrArg (fun z => parameterSection ≫ z) hf
    _ = (parameterSection ≫ pullback.fst b g) ≫ fam := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun z => z ≫ fam) hs

/-- Every scalar specialization evaluates the same whole family. -/
theorem reflectionReceivingEvaluation_natural
    (η₀ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) (U : Type u) [CommRing U] [Algebra κ U] (ρ : T →ₐ[κ] U) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AffineEtaleReduction.affineMap ρ ≫ L.reflectionReceivingEvaluation D i m T η₀ =
      L.reflectionReceivingEvaluation D i m U (ρ.comp η₀) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change AffineEtaleReduction.affineMap ρ ≫
    (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionReducedFamilyPoint D m i) =
      AffineEtaleReduction.affineMap (ρ.comp η₀) ≫ L.reflectionReducedFamilyPoint D m i
  rw [← Category.assoc, ← AffineEtaleReduction.affineMap_comp]

/-- The whole product triangle holds at each receiving parameter. -/
theorem reflectionReceivingEvaluation_product
    (η₀ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier C := Algebra.TensorProduct.rightAlgebra
    L.reflectionReceivingEvaluation D i m T η₀ ≫ L.residualProductMap D m hm =
      AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i ≫
        L.residualSupportedFactor D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier C := Algebra.TensorProduct.rightAlgebra
  change (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionReducedFamilyPoint D m i) ≫
    L.residualProductMap D m hm = _
  rw [Category.assoc, L.reflectionReducedPhi_product D i m hm]

/-- The manuscript's left-centered point, in the same residue group. -/
def reflectionLeftCenteredPoint
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueGroupObject D m
    AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  exact (L.reflectionReceivingEvaluation D i m T η₀)⁻¹ *
    L.reflectionReceivingEvaluation D i m T η₁

/-- The group morphism sends the left-centered point to the same supported product. -/
theorem reflectionLeftCenteredPoint_product
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueGroupObject D m
    letI := L.residualProductGroup D
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier C := Algebra.TensorProduct.rightAlgebra
    L.reflectionLeftCenteredPoint D i m T η₀ η₁ ≫ L.residualProductMap D m hm =
      (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i ≫
        L.residualSupportedFactor D i)⁻¹ *
      (AffineEtaleReduction.affineMap η₁ ≫ L.reflectionUniversalUnitMorphism D i ≫
        L.residualSupportedFactor D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier C := Algebra.TensorProduct.rightAlgebra
  let φ := L.residualProductPointHom D m hm (AffineEtaleReduction.affine (A := κ) T)
  change φ ((L.reflectionReceivingEvaluation D i m T η₀)⁻¹ *
    L.reflectionReceivingEvaluation D i m T η₁) = _
  rw [map_mul, map_inv]
  change (L.reflectionReceivingEvaluation D i m T η₀ ≫ L.residualProductMap D m hm)⁻¹ *
    (L.reflectionReceivingEvaluation D i m T η₁ ≫ L.residualProductMap D m hm) = _
  rw [L.reflectionReceivingEvaluation_product D i m T η₀ hm,
    L.reflectionReceivingEvaluation_product D i m T η₁ hm]

/-- Equal specializations force the left-centered family point to reduce to identity.
No field, reducedness, nonzero, flatness or surjectivity premise is used. -/
theorem reflectionLeftCenteredPoint_specialization
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) (U : Type u) [CommRing U] [Algebra κ U] (ρ : T →ₐ[κ] U)
    (h : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      ρ.comp η₀ = ρ.comp η₁) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueGroupObject D m
    AffineEtaleReduction.affineMap ρ ≫ L.reflectionLeftCenteredPoint D i m T η₀ η₁ =
      (1 : AffineEtaleReduction.affine (A := κ) U ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) C) := L.componentResidueGroupObject D m
  let f : (AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) →*
      (AffineEtaleReduction.affine (A := κ) U ⟶ L.componentResidueObject D m) :=
    AffineEtaleReduction.pointsMap (A := κ) C ρ
  change f ((L.reflectionReceivingEvaluation D i m T η₀)⁻¹ *
    L.reflectionReceivingEvaluation D i m T η₁) = 1
  rw [map_mul, map_inv]
  change (AffineEtaleReduction.affineMap ρ ≫ L.reflectionReceivingEvaluation D i m T η₀)⁻¹ *
    (AffineEtaleReduction.affineMap ρ ≫ L.reflectionReceivingEvaluation D i m T η₁) = 1
  rw [L.reflectionReceivingEvaluation_natural D i m T η₀ U ρ,
    L.reflectionReceivingEvaluation_natural D i m T η₁ U ρ, h]
  exact inv_mul_cancel _

end LocalDensityMass.BasedLattice
