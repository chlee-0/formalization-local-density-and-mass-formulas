import LocalDensityMass.Geometry.Smoothening.AffineDilatation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Affine dilatation schemes. Centers and flat affine-test factorization
are literal. No smoothening center, iteration or termination is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.AffineDilatation
universe u
variable (A : Type u) [CommRing A] [IsDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R : Type u) [CommRing R] [Algebra A R]
variable (π : A) {σ : Type u} (g : σ → R)

def scheme : Scheme := Spec (CommRingCat.of (Ring A F R π g))
def projection : scheme A F R π g ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring A F R π g)))
def morphism : scheme A F R π g ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (comparison A F R π g).toRingHom)

omit [IsDomain A] [IsFractionRing A F] in
theorem morphism_over : morphism A F R π g ≫
    Spec.map (CommRingCat.ofHom (algebraMap A R)) = projection A F R π g := by
  let f : CommRingCat.of A ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap A R)
  let h : CommRingCat.of R ⟶ CommRingCat.of (Ring A F R π g) :=
    CommRingCat.ofHom (comparison A F R π g).toRingHom
  have hc : f ≫ h = CommRingCat.ofHom (algebraMap A (Ring A F R π g)) := by
    ext a
    exact (comparison A F R π g).commutes a
  exact (Spec.map_comp f h).symm.trans
    (congrArg (fun k : CommRingCat.of A ⟶ CommRingCat.of (Ring A F R π g) =>
      Spec.map k) hc)

theorem projection_flat [IsDedekindDomain A] : Flat (projection A F R π g) := by
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

omit [IsDomain A] [IsFractionRing A F] in
theorem projection_locallyOfFiniteType [Finite σ] [Algebra.FiniteType A R] :
    LocallyOfFiniteType (projection A F R π g) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

omit [IsDomain A] [IsFractionRing A F] in
theorem projection_quasiCompact : QuasiCompact (projection A F R π g) := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (Ring A F R π g))))
  infer_instance

/-- Explicit tensor orientation of the generic comparison. -/
def genericRingEquiv (hπ : π ≠ 0) : R ⊗[A] F ≃+* Ring A F R π g ⊗[A] F :=
  (Algebra.TensorProduct.comm A R F).toRingEquiv.trans
    ((genericFiberEquiv A F R π g hπ).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm A F (Ring A F R π g)).toRingEquiv)

@[simp] theorem genericRingEquiv_tmul (hπ : π ≠ 0) (r : R) (f : F) :
    genericRingEquiv A F R π g hπ (r ⊗ₜ[A] f) = comparison A F R π g r ⊗ₜ[A] f := rfl

/-- Spec generic fibers agree, not an assumed generic-fiber formulation. -/
def genericSchemeIso (hπ : π ≠ 0) :
    Limits.pullback (projection A F R π g) (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≅
    Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) :=
  pullbackSpecIso A (Ring A F R π g) F ≪≫
    Scheme.Spec.mapIso (genericRingEquiv A F R π g hπ).toCommRingCatIso.op ≪≫
    (pullbackSpecIso A R F).symm

end LocalDensityMass.AffineDilatation
