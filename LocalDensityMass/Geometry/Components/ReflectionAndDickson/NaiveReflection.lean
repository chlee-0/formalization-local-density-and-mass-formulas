import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonal
import LocalDensityMass.Manuscript.Section04.ReflectionFamilySmoothness

/-! The represented reflection morphism to the naive h isometry scheme.
The source smooth-model lifting property is a separate obligation. -/
noncomputable section
open Module TensorProduct CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ScalarExtension
variable {A T U M : Type*} [CommRing A] [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] [AddCommGroup M] [Module A M] {n : ℕ}

theorem coordinates_natural (b : Basis (Fin n) A M) (φ : T →ₐ[A] U) (v : T ⊗[A] M) :
    (b.baseChange U).equivFun (map φ v) =
      fun j => φ ((b.baseChange T).equivFun v j) := by
  apply (b.baseChange U).equivFun.symm.injective
  change coordinateVector b ((b.baseChange U).equivFun (map φ v)) =
    coordinateVector b (fun j => φ ((b.baseChange T).equivFun v j))
  rw [coordinateVector_coordinates, ← coordinateVector_natural, coordinateVector_coordinates]
end LocalDensityMass.ScalarExtension

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)
variable {T : Type*} [CommRing T] [Algebra A T]

/-- Literal inverse matrices of the tensor reflection. -/
def reflectionMatrixPoint (p : L.TensorReflectionPoint π i hπ T) :
    NaiveOrthogonal.Point L.gram T :=
  NaiveOrthogonal.ofIsometry L.gram (L.tensorBasis (T := T)) (L.tensorPairing (T := T))
    L.tensorPairing_matrix (L.tensorReflection π i hπ p)
    (L.tensorReflectionLinear_pairing π i hπ p)

theorem reflectionMatrixPoint_inverse (p : L.TensorReflectionPoint π i hπ T) :
    (L.reflectionMatrixPoint π i hπ p).inverse =
      (L.reflectionMatrixPoint π i hπ p).matrix := rfl

/-- The point map into the naive coordinate ring. -/
def reflectionPointHom (p : L.TensorReflectionPoint π i hπ T) :
    NaiveOrthogonal.Ring L.gram →ₐ[A] T :=
  NaiveOrthogonal.lift L.gram (L.reflectionMatrixPoint π i hπ p)

theorem reflectionPointHom_agrees (p : L.TensorReflectionPoint π i hπ T) :
    L.naiveOrthogonalRepresented (L.reflectionPointHom π i hπ p) =
      L.tensorReflectionElement π i hπ p := by
  change NaiveOrthogonal.isometriesEquiv L.gram (L.tensorBasis (T := T))
    (L.tensorPairing (T := T)) L.tensorPairing_matrix
    (NaiveOrthogonal.represented _ (NaiveOrthogonal.lift _ _)) = _
  rw [NaiveOrthogonal.represented_lift]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact Matrix.toLin_toMatrix _ _ _

variable {U : Type*} [CommRing U] [Algebra A U]

theorem reflectionMatrix_natural (φ : T →ₐ[A] U)
    (p : L.TensorReflectionPoint π i hπ T) :
    (L.reflectionMatrixPoint π i hπ (p.map φ)).matrix =
      (L.reflectionMatrixPoint π i hπ p).matrix.map φ := by
  ext j k
  change LinearMap.toMatrix (L.tensorBasis (T := U)) (L.tensorBasis (T := U))
      (L.tensorReflection π i hπ (p.map φ)).toLinearMap j k =
    φ (LinearMap.toMatrix (L.tensorBasis (T := T)) (L.tensorBasis (T := T))
      (L.tensorReflection π i hπ p).toLinearMap j k)
  simp only [LinearMap.toMatrix_apply]
  have hb : ScalarExtension.map φ (L.tensorBasis (T := T) k) =
      L.tensorBasis (T := U) k := by
    simp [tensorBasis, Basis.baseChange_apply]
  change (L.tensorBasis (T := U)).equivFun
      (L.tensorReflection π i hπ (p.map φ) (L.tensorBasis (T := U) k)) j =
    φ ((L.tensorBasis (T := T)).equivFun
      (L.tensorReflection π i hπ p (L.tensorBasis (T := T) k)) j)
  rw [← hb, L.tensorReflection_natural]
  exact congrFun (ScalarExtension.coordinates_natural (Pi.basisFun A (Fin n)) φ
    (L.tensorReflection π i hπ p (L.tensorBasis (T := T) k))) j

theorem reflectionMatrixPoint_natural (φ : T →ₐ[A] U)
    (p : L.TensorReflectionPoint π i hπ T) :
    L.reflectionMatrixPoint π i hπ (p.map φ) =
      (L.reflectionMatrixPoint π i hπ p).map L.gram φ := by
  apply NaiveOrthogonal.Point.ext
  · exact L.reflectionMatrix_natural π i hπ φ p
  · change (L.reflectionMatrixPoint π i hπ (p.map φ)).inverse =
      (L.reflectionMatrixPoint π i hπ p).inverse.map φ
    rw [L.reflectionMatrixPoint_inverse, L.reflectionMatrixPoint_inverse]
    exact L.reflectionMatrix_natural π i hπ φ p

theorem reflectionPointHom_natural (φ : T →ₐ[A] U)
    (p : L.TensorReflectionPoint π i hπ T) :
    φ.comp (L.reflectionPointHom π i hπ p) =
      L.reflectionPointHom π i hπ (p.map φ) := by
  unfold reflectionPointHom
  rw [NaiveOrthogonal.lift_natural, ← L.reflectionMatrixPoint_natural]

/-- The universal tensor reflection on the already represented principal open. -/
def reflectionUniversalPoint :
    L.TensorReflectionPoint π i hπ (L.ReflectionOpenRing π i hπ) :=
  L.reflectionOpenRepresented π i hπ _ (AlgHom.id A _)

/-- The coordinate-ring map of the reflection morphism. -/
def reflectionCoordinateHom : NaiveOrthogonal.Ring L.gram →ₐ[A]
    L.ReflectionOpenRing π i hπ :=
  L.reflectionPointHom π i hπ (L.reflectionUniversalPoint π i hπ)

theorem reflectionCoordinateHom_evaluation (f : L.ReflectionOpenRing π i hπ →ₐ[A] T) :
    f.comp (L.reflectionCoordinateHom π i hπ) =
      L.reflectionPointHom π i hπ (L.reflectionOpenRepresented π i hπ T f) := by
  rw [reflectionCoordinateHom, L.reflectionPointHom_natural]
  congr 1
  have h := L.reflectionOpenRepresented_natural π i hπ (L.ReflectionOpenRing π i hπ) f (AlgHom.id A _)
  simpa only [AlgHom.comp_id, reflectionUniversalPoint] using h.symm

/-- Its action on every affine algebra point is literally the checked tensor reflection. -/
theorem reflectionCoordinateHom_action (f : L.ReflectionOpenRing π i hπ →ₐ[A] T) :
    L.naiveOrthogonalRepresented (f.comp (L.reflectionCoordinateHom π i hπ)) =
      L.tensorReflectionElement π i hπ (L.reflectionOpenRepresented π i hπ T f) := by
  rw [L.reflectionCoordinateHom_evaluation, L.reflectionPointHom_agrees]

/-- Source prop4a: the represented reflection map into the naive h-isometry scheme. -/
def reflectionNaiveMorphism : L.reflectionOpenScheme π i hπ ⟶
    NaiveOrthogonal.scheme L.gram :=
  Spec.map (CommRingCat.ofHom (L.reflectionCoordinateHom π i hπ).toRingHom)

/-- The reflection morphism is over Spec A. -/
theorem reflectionNaiveMorphism_over :
    L.reflectionNaiveMorphism π i hπ ≫ NaiveOrthogonal.projection L.gram =
      L.reflectionOpenProjection π i hπ := by
  let f : CommRingCat.of A ⟶ CommRingCat.of (NaiveOrthogonal.Ring L.gram) :=
    CommRingCat.ofHom (algebraMap A (NaiveOrthogonal.Ring L.gram))
  let g : CommRingCat.of (NaiveOrthogonal.Ring L.gram) ⟶
      CommRingCat.of (L.ReflectionOpenRing π i hπ) :=
    CommRingCat.ofHom (L.reflectionCoordinateHom π i hπ).toRingHom
  have hc : f ≫ g = CommRingCat.ofHom (algebraMap A (L.ReflectionOpenRing π i hπ)) := by
    ext a
    exact (L.reflectionCoordinateHom π i hπ).commutes a
  exact (Spec.map_comp f g).symm.trans
    (congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of (L.ReflectionOpenRing π i hπ) =>
      Spec.map h) hc)

end LocalDensityMass.BasedLattice
