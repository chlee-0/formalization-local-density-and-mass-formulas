import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Affine quadratic group points recover receiving algebra
coordinates, with no receiving restrictions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal
attribute [local instance] Over.cartesianMonoidalCategory
variable {A M T U : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)
  [CommRing T] [Algebra A T] [CommRing U] [Algebra A U]

/-- A scalar algebra equivalence retains the whole quadratic point group. -/
def pointMapMulEquiv (e : T ≃ₐ[A] U) : pointGroup b Q T ≃* pointGroup b Q U where
  toFun := pointMap b Q e.toAlgHom
  invFun := pointMap b Q e.symm.toAlgHom
  left_inv g := by
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext
    · ext j k
      change e.symm (e (g.val.matrix j k)) = g.val.matrix j k
      exact e.symm_apply_apply _
    · ext j k
      change e.symm (e (g.val.inverse j k)) = g.val.inverse j k
      exact e.symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    apply NaiveOrthogonal.Point.ext
    · ext j k
      change e (e.symm (g.val.matrix j k)) = g.val.matrix j k
      exact e.apply_symm_apply _
    · ext j k
      change e (e.symm (g.val.inverse j k)) = g.val.inverse j k
      exact e.apply_symm_apply _
  map_mul' := (pointMap b Q e.toAlgHom).map_mul

/-- Affine-scheme group points are the same full quadratic points over
every receiving algebra, including nonreduced and zero algebras. -/
def affinePointsMulEquiv :
    letI := groupObject b Q
    (AffineEtaleReduction.affine (A := A) T ⟶ Over.mk (projection b Q)) ≃* pointGroup b Q T := by
  letI := groupObject b Q
  exact (schemePointsMulEquiv b Q _).trans (pointMapMulEquiv b Q (NaiveOrthogonal.affineGlobalEquiv T))

/-- Both full matrix arrays of the Spec point equal its algebra
representation, not merely its values over fields. -/
theorem affinePointsMulEquiv_affineMap (f : Ring b Q →ₐ[A] T) :
    letI := groupObject b Q
    affinePointsMulEquiv b Q (AffineEtaleReduction.affineMap f) = represented b Q f := by
  letI := groupObject b Q
  change pointMap b Q (NaiveOrthogonal.affineGlobalEquiv T).toAlgHom
    (represented b Q (NaiveOrthogonal.affineOverHomEquiv (Ring b Q) _
      (AffineEtaleReduction.affineMap f))) = represented b Q f
  rw [← represented_natural]
  congr 1
  apply AlgHom.ext
  intro x
  have h : NaiveOrthogonal.globalHomEquiv (Spec (CommRingCat.of T)) (CommRingCat.of (Ring b Q))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom = CommRingCat.ofHom f.toRingHom := by
    rw [NaiveOrthogonal.globalHomEquiv_eq, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun ψ : CommRingCat.of (Ring b Q) ⟶ CommRingCat.of T => ψ x) h

/-- Every affine test point has exactly its ordinary full coordinates. -/
theorem affinePointsMulEquiv_coordinates
    (p : AffineEtaleReduction.affine (A := A) T ⟶ Over.mk (projection b Q)) :
    letI := groupObject b Q
    affinePointsMulEquiv b Q p = represented b Q (AffineEtaleReduction.coordinates (Ring b Q) p) := by
  letI := groupObject b Q
  rw [← AffineEtaleReduction.affineMap_coordinates (Ring b Q) p,
    affinePointsMulEquiv_affineMap, AffineEtaleReduction.coordinates_affineMap]

/-- The extracted target counit represents the receiving identity. -/
theorem represented_one :
    letI := groupObject b Q
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
    represented b Q ((Algebra.ofId A T).comp (AffineEtaleReduction.counit (A := A) (Ring b Q))) = 1 := by
  letI := groupObject b Q
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
  have h := affinePointsMulEquiv_coordinates b Q
    (1 : AffineEtaleReduction.affine (A := A) T ⟶ Over.mk (projection b Q))
  rw [map_one] at h
  exact (h.trans (congrArg (represented b Q)
    (AffineEtaleReduction.coordinates_one (A := A) (Ring b Q) (T := T)))).symm

/-- The base-valued unit has its full counit coordinates. -/
theorem represented_counit :
    letI := groupObject b Q
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
    represented b Q (AffineEtaleReduction.counit (A := A) (Ring b Q)) = 1 := by
  letI := groupObject b Q
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
  have h := represented_one b Q (T := A)
  change represented b Q ((AlgHom.id A A).comp _) = 1 at h
  rw [AlgHom.id_comp] at h
  exact h

/-- The entire target comultiplication represents the receiving product. -/
theorem represented_mul (f g : Ring b Q →ₐ[A] T) :
    letI := groupObject b Q
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
    represented b Q ((Algebra.TensorProduct.productMap f g).comp
      (AffineEtaleReduction.comultiplication (A := A) (Ring b Q))) =
        represented b Q f * represented b Q g := by
  letI := groupObject b Q
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
  have h := (affinePointsMulEquiv b Q (T := T)).map_mul
    (AffineEtaleReduction.affineMap f) (AffineEtaleReduction.affineMap g)
  rw [affinePointsMulEquiv_coordinates,
    affinePointsMulEquiv_affineMap, affinePointsMulEquiv_affineMap] at h
  have hc := AffineEtaleReduction.coordinates_mul (A := A) (Ring b Q)
    (AffineEtaleReduction.affineMap f) (AffineEtaleReduction.affineMap g)
  rw [AffineEtaleReduction.coordinates_affineMap,
    AffineEtaleReduction.coordinates_affineMap] at hc
  exact (congrArg (represented b Q) hc.symm).trans h

variable {S : Type u} [CommRing S] [Algebra A S]
  [GrpObj (AffineEtaleReduction.affine (A := A) S)]

/-- Faithful full coordinate representation reflects the unit test to
the entire counit diagram, before specializing large source aliases. -/
theorem counit_of_points (θ : Ring b Q →ₐ[A] S)
    (h : represented b Q ((AffineEtaleReduction.coordinates S
      (1 : AffineEtaleReduction.affine (A := A) A ⟶ AffineEtaleReduction.affine (A := A) S)).comp θ) = 1) :
    letI := groupObject b Q
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
    (AffineEtaleReduction.counit (A := A) S).comp θ =
      AffineEtaleReduction.counit (A := A) (Ring b Q) := by
  letI := groupObject b Q
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
  apply (represented b Q).injective
  rw [AffineEtaleReduction.coordinates_one] at h
  change represented b Q (((AlgHom.id A A).comp _).comp θ) = 1 at h
  rw [AlgHom.id_comp] at h
  exact h.trans (represented_counit b Q).symm

/-- Universal tensor tests reflect full products to the entire
comultiplication diagram, without field-point detection or reducedness. -/
theorem comultiplication_of_points (θ : Ring b Q →ₐ[A] S)
    (h : ∀ p q : AffineEtaleReduction.affine (A := A) (S ⊗[A] S) ⟶
        AffineEtaleReduction.affine (A := A) S,
      represented b Q ((AffineEtaleReduction.coordinates S (p * q)).comp θ) =
        represented b Q ((AffineEtaleReduction.coordinates S p).comp θ) *
        represented b Q ((AffineEtaleReduction.coordinates S q).comp θ)) :
    letI := groupObject b Q
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
    (AffineEtaleReduction.comultiplication (A := A) S).comp θ =
      (Algebra.TensorProduct.map θ θ).comp
        (AffineEtaleReduction.comultiplication (A := A) (Ring b Q)) := by
  letI := groupObject b Q
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring b Q)) := groupObject b Q
  apply (represented b Q).injective
  have hp := h (AffineEtaleReduction.affineMap Algebra.TensorProduct.includeLeft)
    (AffineEtaleReduction.affineMap Algebra.TensorProduct.includeRight)
  rw [AffineEtaleReduction.coordinates_mul, AffineEtaleReduction.coordinates_affineMap,
    AffineEtaleReduction.coordinates_affineMap] at hp
  have hincl : Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[A] S ⊗[A] S)
      (Algebra.TensorProduct.includeRight : S →ₐ[A] S ⊗[A] S)
      (fun _ _ => Commute.all _ _) = AlgHom.id A (S ⊗[A] S) :=
    ComponentAffine.productMap_inclusions S
  rw [hincl, AlgHom.id_comp] at hp
  have ht := represented_mul b Q
    ((Algebra.TensorProduct.includeLeft : S →ₐ[A] S ⊗[A] S).comp θ)
    ((Algebra.TensorProduct.includeRight : S →ₐ[A] S ⊗[A] S).comp θ)
  rw [ComponentAffine.productMap_map, ComponentAffine.productMap_inclusions, AlgHom.id_comp] at ht
  set_option maxRecDepth 1024 in
    rw [hp, ht]
end LocalDensityMass.QuadraticOrthogonal
