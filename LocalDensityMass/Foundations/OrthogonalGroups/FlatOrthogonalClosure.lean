import LocalDensityMass.Foundations.FlatDescent.FlatClosure
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.NaiveReflection
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The flat affine closure of the naive h generic fiber.
Its reflection-family lift is unconditional; smoothening/model existence is not supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

abbrev FlatClosureRing := FlatClosure.Ring A F (Ring H)
def flatClosureScheme : Scheme := Spec (CommRingCat.of (FlatClosureRing H F))
def flatClosureProjection : flatClosureScheme H F ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (FlatClosureRing H F)))
def flatClosureComparison : flatClosureScheme H F ⟶ scheme H :=
  Spec.map (CommRingCat.ofHom (FlatClosure.quotientMap A F (Ring H)).toRingHom)

omit [IsDomain A] [IsFractionRing A F] in
/-- The coordinate quotient gives a closed immersion. -/
theorem flatClosureComparison_isClosedImmersion :
    IsClosedImmersion (flatClosureComparison H F) :=
  IsClosedImmersion.spec_of_surjective _ (FlatClosure.quotientMap_surjective A F (Ring H))

omit [IsDomain A] [IsFractionRing A F] in
theorem flatClosureComparison_over :
    flatClosureComparison H F ≫ projection H = flatClosureProjection H F := by
  let f : CommRingCat.of A ⟶ CommRingCat.of (Ring H) :=
    CommRingCat.ofHom (algebraMap A (Ring H))
  let g : CommRingCat.of (Ring H) ⟶ CommRingCat.of (FlatClosureRing H F) :=
    CommRingCat.ofHom (FlatClosure.quotientMap A F (Ring H)).toRingHom
  have hc : f ≫ g = CommRingCat.ofHom (algebraMap A (FlatClosureRing H F)) := by
    ext a
    exact (FlatClosure.quotientMap A F (Ring H)).commutes a
  exact (Spec.map_comp f g).symm.trans
    (congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (FlatClosureRing H F) =>
      Spec.map h) hc)

theorem flatClosureProjection_flat [IsDedekindDomain A] :
    Flat (flatClosureProjection H F) := by
  apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

omit [IsDomain A] [IsFractionRing A F] in
theorem flatClosureProjection_locallyOfFiniteType :
    LocallyOfFiniteType (flatClosureProjection H F) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

omit [IsDomain A] [IsFractionRing A F] in
theorem flatClosureProjection_quasiCompact :
    QuasiCompact (flatClosureProjection H F) := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (FlatClosureRing H F))))
  infer_instance

/-- Literal generic-fiber coordinate algebras agree; no generic group certificate. -/
def flatClosureGenericEquiv :
    F ⊗[A] FlatClosureRing H F ≃ₐ[F] F ⊗[A] Ring H :=
  FlatClosure.genericFiberEquiv A F (Ring H)

/-- Canonical coordinate isomorphism in the orientation used by the Spec pullback. -/
def flatClosureGenericRingEquiv :
    Ring H ⊗[A] F ≃+* FlatClosureRing H F ⊗[A] F :=
  (Algebra.TensorProduct.comm A (Ring H) F).toRingEquiv.trans
    ((flatClosureGenericEquiv H F).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm A F (FlatClosureRing H F)).toRingEquiv)

omit [IsDomain A] [IsFractionRing A F] in
@[simp] theorem flatClosureGenericRingEquiv_tmul (r : Ring H) (f : F) :
    flatClosureGenericRingEquiv H F (r ⊗ₜ[A] f) =
      FlatClosure.quotientMap A F (Ring H) r ⊗ₜ[A] f := rfl

/-- Generic fibers are isomorphic through the tensor coordinate maps. -/
def flatClosureGenericSchemeIso :
    CategoryTheory.Limits.pullback (flatClosureProjection H F)
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≅
    CategoryTheory.Limits.pullback (projection H)
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) :=
  pullbackSpecIso A (FlatClosureRing H F) F ≪≫
    Scheme.Spec.mapIso (flatClosureGenericRingEquiv H F).toCommRingCatIso.op ≪≫
    (pullbackSpecIso A (Ring H) F).symm

variable {T : Type*} [CommRing T] [Algebra A T]

/-- H matrix points over torsion-free algebras, not arbitrary special fibers. -/
def flatClosureRepresented [Module.IsTorsionFree A T] :
    (FlatClosureRing H F →ₐ[A] T) ≃ Point H T :=
  (FlatClosure.represented A F (Ring H)).trans (represented H)

/-- In particular the source affine flat-test property has no extra input. -/
def flatClosureRepresented_of_flat [Module.Flat A T] :
    (FlatClosureRing H F →ₐ[A] T) ≃ Point H T := by
  letI : Module.IsTorsionFree A T := FlatClosure.torsionFree_of_flat A
  exact flatClosureRepresented H F

end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- The universal reflection source is flat, so its coordinate map factors without eq2a. -/
def reflectionFlatClosureCoordinateHom : NaiveOrthogonal.FlatClosureRing L.gram F →ₐ[A]
    L.ReflectionOpenRing π i hπ := by
  letI := L.reflectionOpen_smooth π i hπ
  letI : Module.IsTorsionFree A (L.ReflectionOpenRing π i hπ) :=
    FlatClosure.torsionFree_of_flat A
  exact FlatClosure.lift A F (NaiveOrthogonal.Ring L.gram)
    (L.reflectionCoordinateHom π i hπ)

@[simp] theorem reflectionFlatClosureCoordinateHom_comp :
    (L.reflectionFlatClosureCoordinateHom π i hπ).comp
      (FlatClosure.quotientMap A F (NaiveOrthogonal.Ring L.gram)) =
        L.reflectionCoordinateHom π i hπ := by
  letI := L.reflectionOpen_smooth π i hπ
  letI : Module.IsTorsionFree A (L.ReflectionOpenRing π i hπ) :=
    FlatClosure.torsionFree_of_flat A
  exact FlatClosure.lift_quotientMap A F _ _

/-- Reflection-family morphism to the flat closure, not to a smooth model. -/
def reflectionFlatClosureMorphism : L.reflectionOpenScheme π i hπ ⟶
    NaiveOrthogonal.flatClosureScheme L.gram F :=
  Spec.map (CommRingCat.ofHom (L.reflectionFlatClosureCoordinateHom π i hπ).toRingHom)

theorem reflectionFlatClosureMorphism_comp :
    L.reflectionFlatClosureMorphism π i hπ ≫
      NaiveOrthogonal.flatClosureComparison L.gram F =
        L.reflectionNaiveMorphism π i hπ := by
  let f : CommRingCat.of (NaiveOrthogonal.Ring L.gram) ⟶
      CommRingCat.of (NaiveOrthogonal.FlatClosureRing L.gram F) :=
    CommRingCat.ofHom (FlatClosure.quotientMap A F (NaiveOrthogonal.Ring L.gram)).toRingHom
  let g : CommRingCat.of (NaiveOrthogonal.FlatClosureRing L.gram F) ⟶
      CommRingCat.of (L.ReflectionOpenRing π i hπ) :=
    CommRingCat.ofHom (L.reflectionFlatClosureCoordinateHom π i hπ).toRingHom
  have hc : f ≫ g = CommRingCat.ofHom (L.reflectionCoordinateHom π i hπ).toRingHom := by
    exact congrArg (fun φ : NaiveOrthogonal.Ring L.gram →ₐ[A] L.ReflectionOpenRing π i hπ =>
      CommRingCat.ofHom φ.toRingHom) (L.reflectionFlatClosureCoordinateHom_comp π i hπ)
  exact (Spec.map_comp f g).symm.trans
    (congrArg (fun h : CommRingCat.of (NaiveOrthogonal.Ring L.gram) ⟶
      CommRingCat.of (L.ReflectionOpenRing π i hπ) => Spec.map h) hc)

theorem reflectionFlatClosureMorphism_over :
    L.reflectionFlatClosureMorphism π i hπ ≫
      NaiveOrthogonal.flatClosureProjection L.gram F =
        L.reflectionOpenProjection π i hπ := by
  rw [← NaiveOrthogonal.flatClosureComparison_over, ← Category.assoc,
    L.reflectionFlatClosureMorphism_comp, L.reflectionNaiveMorphism_over]

/-- The closed immersion makes the reflection factorization unique. -/
theorem existsUnique_reflectionFlatClosureMorphism :
    ∃! g : L.reflectionOpenScheme π i hπ ⟶
        NaiveOrthogonal.flatClosureScheme L.gram F,
      g ≫ NaiveOrthogonal.flatClosureComparison L.gram F =
        L.reflectionNaiveMorphism π i hπ := by
  letI := NaiveOrthogonal.flatClosureComparison_isClosedImmersion L.gram F
  refine ⟨L.reflectionFlatClosureMorphism π i hπ,
    L.reflectionFlatClosureMorphism_comp π i hπ, ?_⟩
  intro g hg
  apply (cancel_mono (NaiveOrthogonal.flatClosureComparison L.gram F)).mp
  exact hg.trans (L.reflectionFlatClosureMorphism_comp π i hπ).symm

variable {T : Type*} [CommRing T] [Algebra A T]

/-- Evaluation of the closure family retains the reflection over every algebra,
including nonflat and characteristic-two algebras. No point-bijection claim is used. -/
theorem reflectionFlatClosureCoordinateHom_action
    (f : L.ReflectionOpenRing π i hπ →ₐ[A] T) :
    L.naiveOrthogonalRepresented
      ((f.comp (L.reflectionFlatClosureCoordinateHom π i hπ)).comp
        (FlatClosure.quotientMap A F (NaiveOrthogonal.Ring L.gram))) =
      L.tensorReflectionElement π i hπ
        (L.reflectionOpenRepresented π i hπ T f) := by
  rw [AlgHom.comp_assoc, L.reflectionFlatClosureCoordinateHom_comp]
  exact L.reflectionCoordinateHom_action π i hπ f

end LocalDensityMass.BasedLattice
