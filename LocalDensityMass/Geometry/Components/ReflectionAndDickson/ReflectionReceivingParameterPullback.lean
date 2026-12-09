import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawPullback
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawParameter

/-! Receiving parameter pullback comparison on the same rings. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (T : Type u) [CommRing T] [Algebra κ T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- The reduced parameter pullback uses T-left tensor order and the scalar leg. -/
def reflectionReceivingReducedTensorOverIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ T)))).obj
      (AffineEtaleReduction.affine (A := κ) Bred) ≅
        AffineEtaleReduction.affine (A := T) (T ⊗[κ] Bred) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  let f := Spec.map (CommRingCat.ofHom (algebraMap κ Bred))
  let g := Spec.map (CommRingCat.ofHom (algebraMap κ T))
  exact Over.isoMk ((pullbackSymmetry f g) ≪≫ pullbackSpecIso κ T Bred) (by
    change ((pullbackSymmetry f g).hom ≫ (pullbackSpecIso κ T Bred).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[κ] Bred))) =
        pullback.snd f g
    rw [Category.assoc, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst])

/-- The entire receiving algebra equivalence induces both Spec maps. -/
def reflectionReceivingParameterAffineIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AffineEtaleReduction.affine (A := T) (T ⊗[A] R) ≅
      AffineEtaleReduction.affine (A := T) (T ⊗[κ] Bred) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AffineAdditiveTorsorScheme.affineIso T
    («R» := T ⊗[κ] Bred) (S := T ⊗[A] R)
    (L.reflectionRawParameterBaseChangeEquiv D i hi T)

/-- The two-stage receiving pullback has the direct A-tensor affine model. -/
def reflectionReceivingParameterOverIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ T)))).obj
      (AffineEtaleReduction.affine (A := κ) Bred) ≅
        AffineEtaleReduction.affine (A := T) (T ⊗[A] R) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.reflectionReceivingReducedTensorOverIso D i T) ≪≫
    (L.reflectionReceivingParameterAffineIso D i hi T).symm

/-- The inverse retains the entire reduced parameter projection, not just coefficients. -/
theorem reflectionReceivingParameterOverIso_inv_reduced :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterOverIso D i hi T).inv.left ≫
      pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom
        (Spec.map (CommRingCat.ofHom (algebraMap κ T))) =
      Spec.map (CommRingCat.ofHom
        (((L.reflectionRawParameterBaseChangeEquiv D i hi T).toAlgHom.restrictScalars κ).comp
          (Algebra.TensorProduct.includeRight : Bred →ₐ[κ] T ⊗[κ] Bred)).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change ((Spec.map (CommRingCat.ofHom
      (L.reflectionRawParameterBaseChangeEquiv D i hi T).toAlgHom.toRingHom) ≫
    (pullbackSpecIso κ T Bred).inv) ≫
    (pullbackSymmetry
      (Spec.map (CommRingCat.ofHom (algebraMap κ Bred)))
      (Spec.map (CommRingCat.ofHom (algebraMap κ T)))).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap κ Bred)))
        (Spec.map (CommRingCat.ofHom (algebraMap κ T))) = _
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst, Category.assoc,
    pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

/-- The entire quotient parameter map gives the reflection-coordinate leg. -/
theorem reflectionReceivingParameterOverIso_inv_reflection :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterOverIso D i hi T).inv.left ≫
      pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom
        (Spec.map (CommRingCat.ofHom (algebraMap κ T))) ≫
      Spec.map (CommRingCat.ofHom (L.reflectionReducedParameterMap D i).toRingHom) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[A] T ⊗[A] R).toRingHom) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← Category.assoc, L.reflectionReceivingParameterOverIso_inv_reduced, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  change L.reflectionRawParameterBaseChangeEquiv D i hi T
    ((1 : T) ⊗ₜ[κ] (Ideal.Quotient.mk (nilradical B) ((1 : κ) ⊗ₜ[A] r))) =
      (1 : T) ⊗ₜ[A] r
  rw [L.reflectionRawParameterBaseChangeEquiv_tmul_mk, one_smul]

/-- The same receiving pullback inverse keeps its T-structure map. -/
theorem reflectionReceivingParameterOverIso_inv_scalar :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterOverIso D i hi T).inv.left ≫
      pullback.snd (AffineEtaleReduction.affine (A := κ) Bred).hom
        (Spec.map (CommRingCat.ofHom (algebraMap κ T))) =
      (AffineEtaleReduction.affine (A := T) (T ⊗[A] R)).hom := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.reflectionReceivingParameterOverIso D i hi T).inv.w

/-- The same named direct reflection pullback is compared over the receiving Spec T. -/
def reflectionReceivingParameterDirectPullbackIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap κ T)))).obj
      (AffineEtaleReduction.affine (A := κ) Bred) ≅
    Over.mk (pullback.snd
      (L.reflectionOpenProjection D.uniformizer i D.uniformizer_irreducible.ne_zero)
      (Spec.map (CommRingCat.ofHom (algebraMap A T)))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.reflectionReceivingParameterOverIso D i hi T) ≪≫
    (L.reflectionRawPullbackOverIso D i T).symm

end LocalDensityMass.BasedLattice
