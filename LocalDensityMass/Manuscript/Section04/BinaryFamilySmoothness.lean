import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBinaryFamily
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! The principal-open scheme of lem3d, its structure map and its
whole affine-line scalar fibres. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace LocalDensityMass.WallBinaryFamily
universe u
variable {A : Type u} [CommRing A] {j : ℕ}

def scheme (J E : Matrix (Fin j) (Fin j) A) : Scheme := Spec (CommRingCat.of (Ring J E))

theorem scheme_affine (J E : Matrix (Fin j) (Fin j) A) : IsAffine (scheme J E) := by
  change IsAffine (Spec (CommRingCat.of (Ring J E)))
  infer_instance

def projection (J E : Matrix (Fin j) (Fin j) A) : scheme J E ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring J E)))

/-- The binary family is smooth over the base. -/
theorem projection_smooth (J E : Matrix (Fin j) (Fin j) A) : Smooth (projection J E) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (smooth J E)

theorem projection_finiteType (J E : Matrix (Fin j) (Fin j) A) :
    LocallyOfFiniteType (projection J E) ∧ QuasiCompact (projection J E) := by
  letI := projection_smooth J E
  haveI : QuasiCompact (projection J E) := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (Ring J E))))
    infer_instance
  exact ⟨inferInstance,inferInstance⟩

variable {T : Type u} [CommRing T] [Algebra A T]

/-- The scheme pullback is affine one-space, using the localization base-change and the unit-constant determinant. -/
def fiberIso (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) (hJ : IsUnit J.det) :
    pullback (projection J E) (Spec.map (CommRingCat.ofHom (algebraMap A T))) ≅
      Spec (CommRingCat.of (MvPolynomial (Fin 1) T)) :=
  (pullbackSpecIso A (Ring J E) T) ≪≫
    (Scheme.Spec.mapIso ((Algebra.TensorProduct.comm A (Ring J E) T).toRingEquiv.trans
      (scalarEquiv (T := T) J E hEJ hJ).toRingEquiv).toCommRingCatIso.op).symm

/-- The affine-line comparison is over the receiving scalar ring, retaining
the entire second pullback projection. -/
theorem fiberIso_inv_snd (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) (hJ : IsUnit J.det) :
    (fiberIso J E hEJ hJ).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap T (MvPolynomial (Fin 1) T))) := by
  let e := (Algebra.TensorProduct.comm A (Ring J E) T).toRingEquiv.trans
    (scalarEquiv (T := T) J E hEJ hJ).toRingEquiv
  have he : e.toRingHom.comp (Algebra.TensorProduct.includeRight
      (R := A) (A := Ring J E) (B := T)).toRingHom = algebraMap T (MvPolynomial (Fin 1) T) := by
    apply RingHom.ext
    intro t
    change scalarEquiv J E hEJ hJ (t ⊗ₜ[A] (1 : Ring J E)) = algebraMap T _ t
    exact (scalarEquiv J E hEJ hJ).commutes t
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (pullbackSpecIso A (Ring J E) T).inv) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (Ring J E))))
        (Spec.map (CommRingCat.ofHom (algebraMap A T))) =
      Spec.map (CommRingCat.ofHom (algebraMap T (MvPolynomial (Fin 1) T)))
  rw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) he

/-- Every localized coefficient is retained by the first projection. -/
theorem fiberIso_inv_fst (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) (hJ : IsUnit J.det) :
    (fiberIso J E hEJ hJ).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (((Algebra.TensorProduct.comm A (Ring J E) T).toRingEquiv.trans
        (scalarEquiv (T := T) J E hEJ hJ).toRingEquiv).toRingHom.comp
          (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := Ring J E) (B := T)).toRingHom)) := by
  change (Spec.map (CommRingCat.ofHom (((Algebra.TensorProduct.comm A (Ring J E) T).toRingEquiv.trans
        (scalarEquiv (T := T) J E hEJ hJ).toRingEquiv).toRingHom)) ≫
      (pullbackSpecIso A (Ring J E) T).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Ring J E))))
        (Spec.map (CommRingCat.ofHom (algebraMap A T))) = _
  rw [Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
  rfl

variable [IsDomain T]

/-- Entire fibre integrality gives connectedness. No rational-point density
or reducedness premise is used. -/
theorem fiber_integral (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) (hJ : IsUnit J.det) :
    IsIntegral (pullback (projection J E) (Spec.map (CommRingCat.ofHom (algebraMap A T)))) := by
  exact IsIntegral.of_isIso (fiberIso J E hEJ hJ).inv

end LocalDensityMass.WallBinaryFamily
