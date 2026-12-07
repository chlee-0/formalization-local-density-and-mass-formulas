import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The affine reflection open and its smooth structure morphism.
No smooth orthogonal model or component map is postulated. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u v
variable {A : Type u} {F : Type v} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- The reflection open in affine B_i coordinates. -/
def reflectionOpenScheme : Scheme := Spec (CommRingCat.of (L.ReflectionOpenRing π i hπ))

/-- Its structure morphism to Spec A. -/
def reflectionOpenProjection : L.reflectionOpenScheme π i hπ ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (L.ReflectionOpenRing π i hπ)))

/-- The principal-open immersion into the derived n-dimensional affine coordinate space. -/
def reflectionOpenImmersion : L.reflectionOpenScheme π i hπ ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin n) A)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A)
    (L.ReflectionOpenRing π i hπ)))

theorem reflectionOpenImmersion_isOpenImmersion :
    IsOpenImmersion (L.reflectionOpenImmersion π i hπ) := by
  exact IsOpenImmersion.of_isLocalization (L.reflectionPolynomial π i hπ)

/-- The reflection open is smooth by smoothness of its localized coordinate algebra. -/
theorem reflectionOpenProjection_smooth : Smooth (L.reflectionOpenProjection π i hπ) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (L.reflectionOpen_smooth π i hπ)

theorem reflectionOpenProjection_locallyOfFiniteType :
    LocallyOfFiniteType (L.reflectionOpenProjection π i hπ) := by
  letI := L.reflectionOpenProjection_smooth π i hπ
  infer_instance

theorem reflectionOpenProjection_quasiCompact :
    QuasiCompact (L.reflectionOpenProjection π i hπ) := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom
    (algebraMap A (L.ReflectionOpenRing π i hπ))))
  infer_instance

/-- The structure map is the restriction of the affine-space structure map. -/
theorem reflectionOpenProjection_factorization :
    L.reflectionOpenImmersion π i hπ ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) =
        L.reflectionOpenProjection π i hπ := by
  let f : CommRingCat.of A ⟶ CommRingCat.of (MvPolynomial (Fin n) A) :=
    CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))
  let g : CommRingCat.of (MvPolynomial (Fin n) A) ⟶
      CommRingCat.of (L.ReflectionOpenRing π i hπ) :=
    CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) A) (L.ReflectionOpenRing π i hπ))
  have hc : f ≫ g = CommRingCat.ofHom (algebraMap A (L.ReflectionOpenRing π i hπ)) := by
    ext a
    exact (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A)
      (L.ReflectionOpenRing π i hπ) a).symm
  exact (Spec.map_comp f g).symm.trans
    (congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (L.ReflectionOpenRing π i hπ) =>
      Spec.map h) hc)

end LocalDensityMass.BasedLattice
