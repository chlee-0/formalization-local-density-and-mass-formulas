import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceivingParameterPasting
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedProductEquality

/-! Receiving naturality for the same global reflection family.
No receiving field/reducedness/flatness premise is used. -/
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
  (hi : i ∈ L.residualIndices D)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (T : Type u) [CommRing T] [Algebra κ T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "C" => L.componentResidueRing D m
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap κ T))
local notation "q" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (L.reflectionReducedParameterMap D i)))

/-- The reduced family retains every global stage coefficient. -/
theorem reflectionReducedFamilyPoint_stage :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    (L.reflectionReducedFamilyPoint D m i).left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom) =
      q ≫ (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  change Spec.map (CommRingCat.ofHom (L.reflectionReducedFamilyCoordinates D m i).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom) =
    q ≫ Spec.map (CommRingCat.ofHom (L.reflectionFamilyAlgebraMap D m i).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  change L.reflectionReducedFamilyCoordinates D m i ((1 : κ) ⊗ₜ[A] r) =
    L.reflectionReducedParameterMap D i (L.reflectionFamilyAlgebraMap D m i r)
  rw [L.reflectionReducedFamilyCoordinates_tmul, map_one, one_mul]

/-- Receiving base change is applied directly to the same reduced family. -/
def reflectionReceivingFamilyPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Over.pullback g).obj (AffineEtaleReduction.affine (A := κ) Bred) ⟶
      (Over.pullback g).obj (L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Over.pullback g).map (L.reflectionReducedFamilyPoint D m i)

/-- The receiving family has the whole stage projection. -/
theorem reflectionReceivingFamilyPoint_stage :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingFamilyPoint D i m T).left ≫
      pullback.fst (L.componentResidueObject D m).hom g ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom) =
      (pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom g ≫ q) ≫
        (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left := by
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
  let fam : Spec (CommRingCat.of Bred) ⟶ Spec (CommRingCat.of C) :=
    (L.reflectionReducedFamilyPoint D m i).left
  let famT : pullback b g ⟶ pullback c g :=
    (L.reflectionReceivingFamilyPoint D i m T).left
  let stage := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom)
  let original := (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left
  have hf : famT ≫ pullback.fst c g = pullback.fst b g ≫ fam := by
    exact pullback.lift_fst _ _ _
  have hs : fam ≫ stage = q ≫ original :=
    L.reflectionReducedFamilyPoint_stage D i m
  change famT ≫ pullback.fst c g ≫ stage = (pullback.fst b g ≫ q) ≫ original
  calc
    _ = (famT ≫ pullback.fst c g) ≫ stage := (Category.assoc _ _ _).symm
    _ = (pullback.fst b g ≫ fam) ≫ stage := congrArg (fun z => z ≫ stage) hf
    _ = pullback.fst b g ≫ (fam ≫ stage) := Category.assoc _ _ _
    _ = pullback.fst b g ≫ (q ≫ original) := congrArg (fun z => pullback.fst b g ≫ z) hs
    _ = _ := (Category.assoc _ _ _).symm

/-- Receiving base change preserves the entire scalar projection. -/
theorem reflectionReceivingFamilyPoint_scalar :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingFamilyPoint D i m T).left ≫
      pullback.snd (L.componentResidueObject D m).hom g =
      pullback.snd (AffineEtaleReduction.affine (A := κ) Bred).hom g := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.reflectionReceivingFamilyPoint D i m T).w

/-- The global family is base changed directly along the A-to-T map. -/
def initialReflectionReceivingFamilyPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Over.mk (pullback.snd
      (L.reflectionOpenProjection D.uniformizer i D.uniformizer_irreducible.ne_zero)
      (Spec.map (CommRingCat.ofHom (algebraMap A T)))) ⟶
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).obj
      (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).map
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i))

/-- The same receiving family gives its canonical whole stage pullback map. -/
def reflectionReceivingFamilyToStage :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Over.pullback g).obj (AffineEtaleReduction.affine (A := κ) Bred) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).obj
        (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : Spec (CommRingCat.of Bred) ⟶ Spec (CommRingCat.of κ) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Bred))
  let fR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A R))
  let fS : Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) ⟶
      Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (L.geometricDilatationStage D m).carrier))
  let original : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) :=
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left
  let stage : pullback b g ⟶ Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) :=
    (L.reflectionReceivingFamilyPoint D i m T).left ≫
      pullback.fst (L.componentResidueObject D m).hom g ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom)
  have hs : stage = (pullback.fst b g ≫ q) ≫ original :=
    L.reflectionReceivingFamilyPoint_stage D i m T
  have ho : original ≫ fS = fR :=
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).w
  have h : stage ≫ fS = pullback.snd b g ≫
      Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
    calc
      _ = ((pullback.fst b g ≫ q) ≫ original) ≫ fS := congrArg (fun z => z ≫ fS) hs
      _ = (pullback.fst b g ≫ q) ≫ (original ≫ fS) := Category.assoc _ _ _
      _ = (pullback.fst b g ≫ q) ≫ fR := congrArg (fun z => (pullback.fst b g ≫ q) ≫ z) ho
      _ = _ := L.reflectionReceivingParameterPasting_condition D i T
  exact Over.homMk (pullback.lift stage (pullback.snd b g) h)
    (by exact pullback.lift_snd _ _ _)

/-- The receiving family is the same global family after the parameter comparison. -/
theorem reflectionReceivingFamilyPoint_comp_pullbackIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom ≫
      L.initialReflectionReceivingFamilyPoint D i m T =
        L.reflectionReceivingFamilyToStage D i m T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : Spec (CommRingCat.of Bred) ⟶ Spec (CommRingCat.of κ) :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Bred))
  let fR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A R))
  let fS : Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) ⟶
      Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (L.geometricDilatationStage D m).carrier))
  let gs := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let param : pullback b g ⟶ pullback fR gs :=
    (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom.left
  let original : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (L.geometricDilatationStage D m).carrier) :=
    (AffineEtaleReduction.affineMap (L.reflectionFamilyAlgebraMap D m i)).left
  let originalT : pullback fR gs ⟶ pullback fS gs :=
    (L.initialReflectionReceivingFamilyPoint D i m T).left
  let converted : pullback b g ⟶ pullback fS gs :=
    (L.reflectionReceivingFamilyToStage D i m T).left
  let stage := (L.reflectionReceivingFamilyPoint D i m T).left ≫
    pullback.fst (L.componentResidueObject D m).hom g ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (L.geometricDilatationStage D m).carrier →ₐ[A] C).toRingHom)
  have horig : originalT ≫ pullback.fst fS gs = pullback.fst fR gs ≫ original := by
    exact pullback.lift_fst _ _ _
  have hp : param ≫ pullback.fst fR gs = pullback.fst b g ≫ q :=
    L.reflectionReceivingParameterDirectPullbackIso_hom_reflection D i hi T
  have hs : stage = (pullback.fst b g ≫ q) ≫ original :=
    L.reflectionReceivingFamilyPoint_stage D i m T
  have hc : converted ≫ pullback.fst fS gs = stage := by
    exact pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  change param ≫ originalT = converted
  apply pullback.hom_ext
  · calc
      _ = param ≫ (originalT ≫ pullback.fst fS gs) := Category.assoc _ _ _
      _ = param ≫ (pullback.fst fR gs ≫ original) := congrArg (fun z => param ≫ z) horig
      _ = (param ≫ pullback.fst fR gs) ≫ original := (Category.assoc _ _ _).symm
      _ = (pullback.fst b g ≫ q) ≫ original := congrArg (fun z => z ≫ original) hp
      _ = stage := hs.symm
      _ = _ := hc.symm
  · have hl : (param ≫ originalT) ≫ pullback.snd fS gs = pullback.snd b g :=
      ((L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom ≫
        L.initialReflectionReceivingFamilyPoint D i m T).w
    have hr : converted ≫ pullback.snd fS gs = pullback.snd b g :=
      (L.reflectionReceivingFamilyToStage D i m T).w
    exact hl.trans hr.symm

/-- The entire phi/product identity is preserved on every receiving ring. -/
theorem reflectionReceivingFamilyPoint_product :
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
    L.reflectionReceivingFamilyPoint D i m T ≫
      (Over.pullback g).map (L.residualProductMap D m hm) =
        (Over.pullback g).map (L.reflectionUniversalUnitMorphism D i) ≫
          (Over.pullback g).map (L.residualSupportedFactor D i) := by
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
  change (Over.pullback g).map (L.reflectionReducedFamilyPoint D m i) ≫
    (Over.pullback g).map (L.residualProductMap D m hm) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f => (Over.pullback g).map f) (L.reflectionReducedPhi_product D i m hm)

end LocalDensityMass.BasedLattice
