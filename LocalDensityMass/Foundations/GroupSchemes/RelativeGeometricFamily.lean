import LocalDensityMass.Geometry.Components.ReflectionAndDickson.UnramifiedReflection

/-! A family over a receiving scalar algebra is compared to the geometric source using its chosen receiving-to-closure map. The relative
fibre, not the possibly disconnected full base-fibre, is retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (D : DyadicBase A κ)
variable (R O S : Type u) [CommRing R] [Algebra A R]
    [CommRing O] [Algebra A O] [CommRing S] [Algebra A S] [Algebra O S] [IsScalarTower A O S]

/-- The relative geometric fibre, with its same O scalar map. -/
abbrev relativeGeometricFiber (ρ : O →+* AlgebraicClosure κ) :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap O S))) (Spec.map (CommRingCat.ofHom ρ))

/-- The relative family maps to the A-geometric fibre and
keeps both projections. Compatibility is derived from all scalar coefficients. -/
def relativeGeometricFamily :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (ρ : O →ₐ[A] AlgebraicClosure κ) → (R →ₐ[A] S) →
      (relativeGeometricFiber O S ρ.toRingHom ⟶
        pullback (affine (A := A) R).hom (geometricResidueMap (A := A) D)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ f
  refine pullback.lift
    (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom f.toRingHom)) (pullback.snd _ _) ?_
  have h1 : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (affine (A := A) R).hom =
      Spec.map (CommRingCat.ofHom (algebraMap O S)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A O)) := by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact (f.commutes a).trans (IsScalarTower.algebraMap_apply A O S a)
  have h2 : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A O)) = geometricResidueMap (A := A) D := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ρ.commutes a
  rw [Category.assoc, h1, ← Category.assoc, pullback.condition, Category.assoc, h2]

/-- An O-valued evaluation supplies its point on the relative fibre. -/
def relativeGeometricEvaluation (ρ : O →+* AlgebraicClosure κ) (ε : S →ₐ[O] O) :
    Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶ relativeGeometricFiber O S ρ :=
  pullback.lift (Spec.map (CommRingCat.ofHom (ρ.comp ε.toRingHom))) (𝟙 _) (by
    rw [Category.id_comp, ← Spec.map_comp]
    congr 1
    ext o
    change ρ (ε (algebraMap O S o)) = ρ o
    rw [ε.commutes, Algebra.algebraMap_self_apply])

/-- Both projections give the entire geometric evaluation after the
family map, with every receiving coefficient and its chosen embedding. -/
theorem relativeGeometricFamily_evaluation :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : O →ₐ[A] AlgebraicClosure κ) (f : R →ₐ[A] S) (ε : S →ₐ[O] O),
      relativeGeometricEvaluation O S ρ.toRingHom ε ≫ relativeGeometricFamily D R O S ρ f =
        geometricAlgebraPoint D R O ρ ((ε.restrictScalars A).comp f) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ f ε
  apply pullback.hom_ext
  · rw [Category.assoc]
    change relativeGeometricEvaluation O S ρ.toRingHom ε ≫
      (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, ← Category.assoc]
    change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
    rw [pullback.lift_fst, geometricAlgebraPoint_fst, ← Spec.map_comp]
    rfl
  · rw [Category.assoc]
    change relativeGeometricEvaluation O S ρ.toRingHom ε ≫
      (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
    rw [pullback.lift_snd]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, geometricAlgebraPoint_snd]
end LocalDensityMass.BasedLattice
