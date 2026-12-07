import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueTestCoordinates

/-! Entire coordinates of residue pullback groups on arbitrary algebra
 tests, including their carrier operation laws. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ResidueAffineGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {A k : Type u} [CommRing A] [Field k] [Algebra A k]
variable (R : Type u) [CommRing R] [Algebra A R]
  [GrpObj (AffineEtaleReduction.affine (A := A) R)]

/-- The group transported to the order residue tensor. -/
def groupObject : GrpObj (AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) := by
  letI : GrpObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap A k)))).obj
      (AffineEtaleReduction.affine (A := A) R)) := Functor.grpObjObj
  exact GrpObj.ofIso (ComponentAffine.residueTensorIso (A := A) (k := k) (R := R))

variable {T : Type u} [CommRing T] [Algebra A T] [Algebra k T] [IsScalarTower A k T]

/-- Both scalar maps give the same base-affine test. -/
def testIso : AffineEtaleReduction.affine (A := A) T ≅
    Over.mk ((AffineEtaleReduction.affine (A := k) T).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A k))) := by
  apply ScalarFiber.testMapIso
  change Spec.map (CommRingCat.ofHom (algebraMap A T)) =
    Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A k))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (IsScalarTower.algebraMap_eq A k T)

/-- All residue-algebra test points have an carrier group
MulEquiv, using the pullback and tensor-Spec isomorphism. -/
def pointsMulEquiv :
    letI := groupObject (A := A) (k := k) R
    (AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) ≃*
        (AffineEtaleReduction.affine (A := A) T ⟶ AffineEtaleReduction.affine (A := A) R) := by
  letI := groupObject (A := A) (k := k) R
  let d := Spec.map (CommRingCat.ofHom (algebraMap A k))
  let G := AffineEtaleReduction.affine (A := A) R
  let X := AffineEtaleReduction.affine (A := k) T
  letI : GrpObj ((Over.pullback d).obj G) := Functor.grpObjObj
  let e := ComponentAffine.residueTensorIso (A := A) (k := k) (R := R)
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.symm.hom := show IsMonHom e.inv from inferInstance
  exact (ScalarFiber.postIsoPoints e.symm X).trans
    ((ScalarFiber.testPointsMulEquiv d G X).trans
      (ScalarFiber.preIsoPoints G (testIso (A := A) (k := k) (T := T))))

/-- The entire first pullback projection is the carrier inclusion. -/
theorem pointsMulEquiv_firstProjection
    (p : AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) :
    letI := groupObject (A := A) (k := k) R
    (pointsMulEquiv (A := A) (k := k) R p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[A] k ⊗[A] R).toRingHom) := by
  letI := groupObject (A := A) (k := k) R
  change (𝟙 (Spec (.of T))) ≫
    ((p.left ≫ (ComponentAffine.residueTensorIso (A := A) (k := k) (R := R)).inv.left) ≫
      pullback.fst _ _) = _
  rw [Category.id_comp, Category.assoc, ComponentAffine.residueTensorIso_inv_fst]

/-- Every carrier coefficient agrees with the ordinary
residue-algebra test, with no receiving smoothness/reducedness assumption. -/
theorem pointsMulEquiv_carrier
    (p : AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) :
    letI := groupObject (A := A) (k := k) R
    AffineEtaleReduction.coordinates R (pointsMulEquiv (A := A) (k := k) R p) =
      ((AffineEtaleReduction.coordinates (k ⊗[A] R) p).restrictScalars A).comp
        Algebra.TensorProduct.includeRight := by
  letI := groupObject (A := A) (k := k) R
  apply AlgHom.ext
  intro r
  have h : Spec.map (CommRingCat.ofHom
      (AffineEtaleReduction.coordinates R (pointsMulEquiv (A := A) (k := k) R p)).toRingHom) =
      Spec.map (CommRingCat.ofHom
        ((((AffineEtaleReduction.coordinates (k ⊗[A] R) p).restrictScalars A).comp
          Algebra.TensorProduct.includeRight).toRingHom)) := by
    change Spec.map (Spec.preimage (pointsMulEquiv (A := A) (k := k) R p).left) =
      Spec.map (CommRingCat.ofHom ((AffineEtaleReduction.coordinates (k ⊗[A] R) p).toRingHom.comp
        (Algebra.TensorProduct.includeRight : R →ₐ[A] k ⊗[A] R).toRingHom))
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage _) = Spec.map (Spec.preimage p.left) ≫ _
    rw [Spec.map_preimage, Spec.map_preimage, pointsMulEquiv_firstProjection]
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of T => f r) (Spec.map_injective h)

/-- Carrier coordinate evaluation of each residue test. -/
def carrier (p : AffineEtaleReduction.affine (A := k) T ⟶
    AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) : R →ₐ[A] T :=
  ((AffineEtaleReduction.coordinates (k ⊗[A] R) p).restrictScalars A).comp
    Algebra.TensorProduct.includeRight

/-- The residue-group identity retains the entire counit. -/
theorem carrier_one :
    letI := groupObject (A := A) (k := k) R
    carrier (A := A) (k := k) R (1 : AffineEtaleReduction.affine (A := k) T ⟶ _) =
      (Algebra.ofId A T).comp (AffineEtaleReduction.counit (A := A) R) := by
  letI := groupObject (A := A) (k := k) R
  rw [carrier, ← pointsMulEquiv_carrier, map_one, AffineEtaleReduction.coordinates_one]

/-- Both residue-group inverse maps retain every coefficient. -/
theorem carrier_inv
    (p : AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) :
    letI := groupObject (A := A) (k := k) R
    carrier (A := A) (k := k) R p⁻¹ =
      (carrier (A := A) (k := k) R p).comp (AffineEtaleReduction.coinverse (A := A) R) := by
  letI := groupObject (A := A) (k := k) R
  rw [carrier, ← pointsMulEquiv_carrier, map_inv, AffineEtaleReduction.coordinates_inv,
    pointsMulEquiv_carrier]
  rfl

/-- The residue multiplication retains the entire source
comultiplication on every receiving algebra, including zero tests. -/
theorem carrier_mul
    (p q : AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (k ⊗[A] R)) :
    letI := groupObject (A := A) (k := k) R
    carrier (A := A) (k := k) R (p * q) =
      (Algebra.TensorProduct.productMap (carrier (A := A) (k := k) R p)
        (carrier (A := A) (k := k) R q)).comp
          (AffineEtaleReduction.comultiplication (A := A) R) := by
  letI := groupObject (A := A) (k := k) R
  rw [carrier, ← pointsMulEquiv_carrier, map_mul, AffineEtaleReduction.coordinates_mul,
    pointsMulEquiv_carrier, pointsMulEquiv_carrier]
  rfl
end LocalDensityMass.ResidueAffineGroup
