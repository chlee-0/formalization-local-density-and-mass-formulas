import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReceivingParameterPullback

/-! Whole receiving projection legs and their canonical pullback lift.
The receiving ring is arbitrary. No assertion of receiving reducedness is used. -/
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
local notation "f" => L.reflectionOpenProjection D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "q" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (L.reflectionReducedParameterMap D i)))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap κ T))

/-- The direct comparison preserves the entire reflection leg. -/
theorem reflectionReceivingParameterDirectPullbackIso_hom_reflection :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom.left ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A T))) =
        pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom g ≫ q := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let E := L.reflectionReceivingParameterOverIso D i hi T
  have hE : E.inv.left ≫ E.hom.left = 𝟙 _ := by
    change (E.inv ≫ E.hom).left = _
    rw [E.inv_hom_id]
    rfl
  apply (cancel_epi E.inv.left).mp
  change E.inv.left ≫ ((E.hom.left ≫
    (L.reflectionRawPullbackIso D i T).inv) ≫ pullback.fst f _) = _
  simp only [Category.assoc]
  rw [← Category.assoc E.inv.left E.hom.left, hE, Category.id_comp,
    L.reflectionRawPullbackIso_inv_reflection]
  exact (L.reflectionReceivingParameterOverIso_inv_reflection D i hi T).symm

/-- The direct comparison preserves the receiving scalar projection. -/
theorem reflectionReceivingParameterDirectPullbackIso_hom_scalar :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom.left ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A T))) =
        pullback.snd (AffineEtaleReduction.affine (A := κ) Bred).hom g := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom.w

/-- The two legs commute over Spec A before the active-fibre Iso is used. -/
theorem reflectionReceivingParameterPasting_condition :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom g ≫ q) ≫ f =
      pullback.snd (AffineEtaleReduction.affine (A := κ) Bred).hom g ≫
        Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change
    (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap κ Bred))) g ≫ q) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A R)) =
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap κ Bred))) g ≫
      Spec.map (CommRingCat.ofHom (algebraMap A T))
  have hq : q ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) =
      Spec.map (CommRingCat.ofHom (algebraMap κ Bred)) ≫
      Spec.map (CommRingCat.ofHom D.reduction) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact (L.reflectionReducedParameterMap D i).commutes a
  rw [Category.assoc, hq, ← Category.assoc, pullback.condition,
    Category.assoc, ← Spec.map_comp]
  rfl

/-- Canonical receiving pasting: the universal lift of the two whole legs. -/
def reflectionReceivingParameterPasting :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Over.pullback g).obj (AffineEtaleReduction.affine (A := κ) Bred) ⟶
      Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A T)))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Over.homMk
    (pullback.lift
      (pullback.fst (AffineEtaleReduction.affine (A := κ) Bred).hom g ≫ q)
      (pullback.snd (AffineEtaleReduction.affine (A := κ) Bred).hom g)
      (L.reflectionReceivingParameterPasting_condition D i T))
    (by exact pullback.lift_snd _ _ _)

/-- The tensor comparison is the canonical pasting on the same pullbacks. -/
theorem reflectionReceivingParameterDirectPullbackIso_hom_eq_pasting :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom =
      L.reflectionReceivingParameterPasting D i T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Over.OverMorphism.ext
  change (L.reflectionReceivingParameterDirectPullbackIso D i hi T).hom.left =
    pullback.lift _ _ _
  apply pullback.hom_ext
  · exact (L.reflectionReceivingParameterDirectPullbackIso_hom_reflection
      D i hi T).trans (pullback.lift_fst _ _ _).symm
  · exact (L.reflectionReceivingParameterDirectPullbackIso_hom_scalar
      D i hi T).trans (pullback.lift_snd _ _ _).symm

end LocalDensityMass.BasedLattice
