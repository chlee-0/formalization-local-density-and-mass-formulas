import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentAlgebra
import LocalDensityMass.Geometry.Components.RationalDescent.ScalarComponents

/-! Semilinear scalar maps on the tensor/component coordinates.
No scalar-action, idempotent permutation or coordinate-descent certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
namespace LocalDensityMass
universe u

namespace FiniteComponentIdempotents
variable {R C : Type u} [CommRing R] [TopologicalSpace C] [DiscreteTopology C]
variable (q : PrimeSpectrum R → C) (hq : Continuous q)

/-- Prime-class naturality forces the unique base ring idempotent
permutation. No reducedness or idempotent-action certificate. -/
theorem idempotent_map (e : R ≃+* R) (t : C ≃ C)
    (h : ∀ p, q (PrimeSpectrum.comap e.toRingHom p) = t (q p)) (c : C) :
    e (idempotent q hq c) = idempotent q hq (t.symm c) := by
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem
    ((idempotent_idem q hq c).map e) (idempotent_idem q hq (t.symm c))
  ext p
  change e (idempotent q hq c) ∉ p.asIdeal ↔ idempotent q hq (t.symm c) ∉ p.asIdeal
  change idempotent q hq c ∉ (PrimeSpectrum.comap e.toRingHom p).asIdeal ↔ _
  rw [idempotent_not_mem, idempotent_not_mem, h]
  exact t.apply_eq_iff_eq_symm_apply

end FiniteComponentIdempotents

namespace SemilinearFunctions
variable {k K C : Type u} [CommRing k] [CommRing K] [Algebra k K]

/-- Semilinear function-algebra automorphism, retaining all values. -/
def scalarEquiv (σ : K ≃ₐ[k] K) (t : C ≃ C) : (C → K) ≃ₐ[k] (C → K) where
  toFun f c := σ (f (t c))
  invFun f c := σ.symm (f (t.symm c))
  left_inv f := by ext c; simp
  right_inv f := by ext c; simp
  map_add' f g := by ext c; exact σ.map_add _ _
  map_mul' f g := by ext c; exact σ.map_mul _ _
  commutes' r := by ext c; exact σ.commutes r

/-- Every coefficient and class permutation has its literal scalar value. -/
theorem scalarEquiv_apply (σ : K ≃ₐ[k] K) (t : C ≃ C) (f : C → K) (c : C) :
    scalarEquiv σ t f c = σ (f (t c)) := rfl

/-- A genuinely fixed component class has a fixed characteristic function. -/
theorem scalarEquiv_single [DecidableEq C] (σ : K ≃ₐ[k] K) (t : C ≃ C)
    (c : C) (hc : t c = c) : scalarEquiv σ t (Pi.single c 1) = Pi.single c 1 := by
  ext x
  by_cases hx : x = c
  · subst x
    change σ (Pi.single (M := fun _ : C => K) c 1 (t c)) =
      Pi.single (M := fun _ : C => K) c 1 c
    rw [hc, Pi.single_eq_same, map_one]
  · have ht : t x ≠ c := by
      intro h
      exact hx (t.injective (h.trans hc.symm))
    simp only [scalarEquiv_apply, Pi.single_apply, if_neg hx, if_neg ht, map_zero]

end SemilinearFunctions

namespace FiniteComponentIdempotents
variable {R C k K : Type u} [CommRing R] [TopologicalSpace C] [DiscreteTopology C]
  [Fintype C] [CommRing k] [CommRing K] [Algebra k K] [Algebra K R]
variable (q : PrimeSpectrum R → C) (hq : Continuous q)

/-- Entire coordinate naturality follows from scalar coefficients and
prime-class diagram, not a coordinate-naturality certificate. -/
theorem splitAlgebraMap_scalar (e : R ≃+* R) (σ : K ≃ₐ[k] K) (t : C ≃ C)
    (hcoeff : ∀ k, e (algebraMap K R k) = algebraMap K R (σ k))
    (hclass : ∀ p, q (PrimeSpectrum.comap e.toRingHom p) = t (q p)) (f : C → K) :
    e (splitAlgebraMap q hq f) = splitAlgebraMap q hq (SemilinearFunctions.scalarEquiv σ t f) := by
  rw [splitAlgebraMap_apply, map_sum, splitAlgebraMap_apply]
  simp_rw [map_mul, hcoeff, idempotent_map q hq e t hclass]
  simpa only [SemilinearFunctions.scalarEquiv_apply, Equiv.symm_apply_apply] using
    (Equiv.sum_comp t (fun c => algebraMap K R (σ (f c)) * idempotent q hq (t.symm c))).symm

end FiniteComponentIdempotents

namespace BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Scalar change on same tensor ring: identity on source and σ on K. -/
def componentTensorScalarEquiv (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.geometricComponentRing D m ≃+* L.geometricComponentRing D m := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact (Algebra.TensorProduct.congr
    (AlgEquiv.refl : (L.geometricDilatationStage D m).carrier ≃ₐ[A] _)
    (scalarAlgebraEquiv D σ)).toRingEquiv

/-- Every tensor coefficient has the semilinear scalar value. -/
theorem componentTensorScalarEquiv_tmul (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (r : (L.geometricDilatationStage D m).carrier) (k : AlgebraicClosure κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.componentTensorScalarEquiv D m σ (r ⊗ₜ[A] k) = r ⊗ₜ[A] σ k := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- The tensor scalar map EQUALS the retained geometric scalar map
through same Spec iso, proven by both whole pullback projections. -/
theorem componentTensorScalarEquiv_spec (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    Spec.map (CommRingCat.ofHom (L.componentTensorScalarEquiv D m σ).toRingHom) ≫
      (L.geometricComponentSpecIso D m).inv =
    (L.geometricComponentSpecIso D m).inv ≫ (L.geometricScalarIso D m σ).hom := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let R := (L.geometricDilatationStage D m).carrier
  let B := L.geometricComponentRing D m
  let G := affine (A := A) R
  let b := geometricResidueMap (A := A) D
  let X : Scheme.{u} := pullback G.hom b
  let i : X ≅ Spec (CommRingCat.of B) := L.geometricComponentSpecIso D m
  let er : CommRingCat.of B ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (L.componentTensorScalarEquiv D m σ).toRingHom
  let a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B) := Spec.map er
  let sk : CommRingCat.of (AlgebraicClosure κ) ⟶ CommRingCat.of (AlgebraicClosure κ) :=
    CommRingCat.ofHom σ.toRingHom
  let t : X ⟶ X := (L.geometricScalarIso D m σ).hom
  let sf : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶ Spec (CommRingCat.of (AlgebraicClosure κ)) :=
    (scalarFieldIso σ).hom
  let pf : X ⟶ G.left := pullback.fst G.hom b
  let ps : X ⟶ Spec (CommRingCat.of (AlgebraicClosure κ)) := pullback.snd G.hom b
  let il : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := R) (B := AlgebraicClosure κ)).toRingHom
  let ir : CommRingCat.of (AlgebraicClosure κ) ⟶ CommRingCat.of B := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AlgebraicClosure κ)).toRingHom
  have hif : i.inv ≫ pf = Spec.map il := pullbackSpecIso_inv_fst A R (AlgebraicClosure κ)
  have his : i.inv ≫ ps = Spec.map ir := pullbackSpecIso_inv_snd A R (AlgebraicClosure κ)
  have htf : t ≫ pf = pf := L.geometricScalarIso_fst D m σ
  have hts : t ≫ ps = ps ≫ sf := L.geometricScalarIso_snd D m σ
  have hl : il ≫ er = il := by
    ext r
    change L.componentTensorScalarEquiv D m σ (r ⊗ₜ[A] (1 : AlgebraicClosure κ)) = r ⊗ₜ[A] 1
    simpa only [map_one] using L.componentTensorScalarEquiv_tmul D m σ r 1
  have hr : ir ≫ er = sk ≫ ir := by
    ext k
    change L.componentTensorScalarEquiv D m σ ((1 : R) ⊗ₜ[A] k) = 1 ⊗ₜ[A] σ k
    exact L.componentTensorScalarEquiv_tmul D m σ 1 k
  have haf : a ≫ Spec.map il = Spec.map il :=
    (Spec.map_comp il er).symm.trans (congrArg (fun f => Spec.map f) hl)
  have has : a ≫ Spec.map ir = Spec.map ir ≫ sf :=
    (Spec.map_comp ir er).symm.trans
      ((congrArg (fun f => Spec.map f) hr).trans (Spec.map_comp sk ir))
  apply pullback.hom_ext
  · exact (Category.assoc a i.inv pf).trans
      ((congrArg (fun f => a ≫ f) hif).trans
        (haf.trans (hif.symm.trans
          ((congrArg (fun f => i.inv ≫ f) htf.symm).trans (Category.assoc i.inv t pf).symm))))
  · exact (Category.assoc a i.inv ps).trans
      ((congrArg (fun f => a ≫ f) his).trans
        (has.trans ((congrArg (fun f => f ≫ sf) his.symm).trans
          ((Category.assoc i.inv ps sf).trans
            ((congrArg (fun f => i.inv ≫ f) hts.symm).trans (Category.assoc i.inv t ps).symm)))))

/-- Every prime follows same old scalar component permutation. -/
theorem componentTensorScalarEquiv_classes (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (p : PrimeSpectrum (L.geometricComponentRing D m)) :
    L.geometricPrimeComponent D m
      (PrimeSpectrum.comap (L.componentTensorScalarEquiv D m σ).toRingHom p) =
      L.scalarComponentEquiv D m σ (L.geometricPrimeComponent D m p) := by
  change L.geometricComponentClass D m
    ((L.geometricComponentSpecIso D m).inv
      (PrimeSpectrum.comap (L.componentTensorScalarEquiv D m σ).toRingHom p)) =
    L.scalarComponentEquiv D m σ (L.geometricComponentClass D m
      ((L.geometricComponentSpecIso D m).inv p))
  rw [scalarComponentEquiv_class]
  exact congrArg (L.geometricComponentClass D m)
    (congrArg (fun f : Spec (CommRingCat.of (L.geometricComponentRing D m)) ⟶
      L.geometricFiber D m => f p) (L.componentTensorScalarEquiv_spec D m σ))

/-- Entire-ring idempotent permutation, derived from full prime classes. -/
theorem componentTensorScalarEquiv_idempotent (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m) :
    L.componentTensorScalarEquiv D m σ (L.geometricComponentIdempotent D m c) =
      L.geometricComponentIdempotent D m ((L.scalarComponentEquiv D m σ).symm c) := by
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.idempotent_map _ _ _ _
    (L.componentTensorScalarEquiv_classes D m σ) c

/-- Every geometric field coefficient has its scalar twist. -/
theorem componentTensorScalarEquiv_coeff (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (k : AlgebraicClosure κ) :
    letI := L.geometricComponentRingAlgebra D m
    L.componentTensorScalarEquiv D m σ
      (algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) k) =
      algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) (σ k) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.geometricComponentRingAlgebra D m
  exact L.componentTensorScalarEquiv_tmul D m σ 1 k

/-- Semilinear automorphism of same split component-function algebra
is κ-linear, not K-linear. The old component permutation is retained. -/
def splitComponentScalarEquiv (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.splitComponentAlgebra D m ≃ₐ[κ] L.splitComponentAlgebra D m :=
  SemilinearFunctions.scalarEquiv σ (L.scalarComponentEquiv D m σ)

/-- ALL split coordinates retain their literal scalar/permutation values. -/
theorem splitComponentScalarEquiv_apply (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (f : L.splitComponentAlgebra D m) (c : L.geometricComponents D m) :
    L.splitComponentScalarEquiv D m σ f c = σ (f (L.scalarComponentEquiv D m σ c)) := rfl

/-- Entire coordinate map commutes with the semilinear maps. -/
theorem splitComponentCoordinateMap_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (f : L.splitComponentAlgebra D m) :
    letI := L.geometricComponentRingAlgebra D m
    L.componentTensorScalarEquiv D m σ (L.splitComponentCoordinateMap D m f) =
      L.splitComponentCoordinateMap D m (L.splitComponentScalarEquiv D m σ f) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  letI := L.geometricComponents_discrete D m
  exact FiniteComponentIdempotents.splitAlgebraMap_scalar _ _ _ _ _
    (L.componentTensorScalarEquiv_coeff D m σ)
    (L.componentTensorScalarEquiv_classes D m σ) f

/-- κ-scalars on the same tensor ring, through right K-scalars. -/
def geometricComponentRingKappaAlgebra (m : ℕ) :
    Algebra κ (L.geometricComponentRing D m) := by
  letI := L.geometricComponentRingAlgebra D m
  exact ((algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m)).comp
    (algebraMap κ (AlgebraicClosure κ))).toAlgebra

/-- Entire κ→K→tensor scalar tower is derived from coefficient maps. -/
theorem geometricComponentRing_kappaTower (m : ℕ) :
    letI := L.geometricComponentRingAlgebra D m
    letI := L.geometricComponentRingKappaAlgebra D m
    IsScalarTower κ (AlgebraicClosure κ) (L.geometricComponentRing D m) := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- κ-algebra tensor automorphism, with same ring map. -/
def componentTensorScalarAlgEquiv (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    L.geometricComponentRing D m ≃ₐ[κ] L.geometricComponentRing D m := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  refine { __ := L.componentTensorScalarEquiv D m σ, commutes' := ?_ }
  intro k
  change L.componentTensorScalarEquiv D m σ
    (algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m)
      (algebraMap κ (AlgebraicClosure κ) k)) = _
  rw [componentTensorScalarEquiv_coeff, σ.commutes]
  rfl

/-- Coordinate map over κ, derived from the scalar tower. -/
def splitComponentCoordinateMapKappa (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    L.splitComponentAlgebra D m →ₐ[κ] L.geometricComponentRing D m := by
  letI := L.geometricComponentRingAlgebra D m
  letI := L.geometricComponentRingKappaAlgebra D m
  letI := L.geometricComponentRing_kappaTower D m
  exact (L.splitComponentCoordinateMap D m).restrictScalars κ

/-- Entire base-κ-algebra diagram, retaining the coordinate map. -/
theorem splitComponentCoordinateMapKappa_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    (L.componentTensorScalarAlgEquiv D m σ).toAlgHom.comp
      (L.splitComponentCoordinateMapKappa D m) =
      (L.splitComponentCoordinateMapKappa D m).comp
        (L.splitComponentScalarEquiv D m σ).toAlgHom := by
  letI := L.geometricComponentRingKappaAlgebra D m
  ext f
  exact L.splitComponentCoordinateMap_scalar D m σ f

/-- Identity scalar gives the entire identity split-algebra map. -/
theorem splitComponentScalarEquiv_refl (m : ℕ) :
    L.splitComponentScalarEquiv D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) =
      AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro f
  ext c
  change f (L.scalarComponentEquiv D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) c) = f c
  rw [scalarComponentEquiv_refl]

/-- Full split-algebra composition uses same contravariant class order. -/
theorem splitComponentScalarEquiv_trans (m : ℕ)
    (σ τ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.splitComponentScalarEquiv D m (σ.trans τ) =
      (L.splitComponentScalarEquiv D m σ).trans (L.splitComponentScalarEquiv D m τ) := by
  apply AlgEquiv.ext
  intro f
  ext c
  change τ (σ (f (L.scalarComponentEquiv D m (σ.trans τ) c))) =
    τ (σ (f (L.scalarComponentEquiv D m σ (L.scalarComponentEquiv D m τ c))))
  rw [scalarComponentEquiv_trans]

/-- Left Galois representation on the split function algebra. -/
def splitComponentGaloisRepresentation (m : ℕ) :
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →*
      (L.splitComponentAlgebra D m ≃ₐ[κ] L.splitComponentAlgebra D m) where
  toFun := L.splitComponentScalarEquiv D m
  map_one' := L.splitComponentScalarEquiv_refl D m
  map_mul' σ τ := L.splitComponentScalarEquiv_trans D m τ σ

/-- Scalar iso of the split geometric target, from its ring automorphism. -/
def splitComponentScalarSchemeIso (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.splitComponentScheme D m ≅ L.splitComponentScheme D m :=
  Scheme.Spec.mapIso (L.splitComponentScalarEquiv D m σ).toRingEquiv.toCommRingCatIso.op

/-- Entire split target field projection has the scalar automorphism. -/
theorem splitComponentScalarSchemeIso_projection (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.splitComponentScalarSchemeIso D m σ).hom ≫ L.splitComponentProjection D m =
      L.splitComponentProjection D m ≫ (scalarFieldIso σ).hom := by
  change Spec.map (CommRingCat.ofHom (L.splitComponentScalarEquiv D m σ).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m))) =
    Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure κ) (L.splitComponentAlgebra D m))) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- Scalar iso commutes with same tensor Spec iso in full. -/
theorem geometricComponentSpecIso_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m σ).hom ≫ (L.geometricComponentSpecIso D m).hom =
      (L.geometricComponentSpecIso D m).hom ≫
        Spec.map (CommRingCat.ofHom (L.componentTensorScalarEquiv D m σ).toRingHom) := by
  have h := congrArg (fun f : Spec (CommRingCat.of (L.geometricComponentRing D m)) ⟶
    L.geometricFiber D m => (L.geometricComponentSpecIso D m).hom ≫
      f ≫ (L.geometricComponentSpecIso D m).hom)
    (L.componentTensorScalarEquiv_spec D m σ)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h.symm

/-- Entire source-to-split-target morphism is scalar natural, from the
full coordinate equation. No equality merely on finite points is substituted. -/
theorem splitComponentSchemeMap_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m σ).hom ≫ L.splitComponentSchemeMap D m =
      L.splitComponentSchemeMap D m ≫ (L.splitComponentScalarSchemeIso D m σ).hom := by
  letI := L.geometricComponentRingAlgebra D m
  have h : (L.componentTensorScalarEquiv D m σ).toRingHom.comp
      (L.splitComponentCoordinateMap D m).toRingHom =
      (L.splitComponentCoordinateMap D m).toRingHom.comp
        (L.splitComponentScalarEquiv D m σ).toRingHom := by
    ext f
    exact L.splitComponentCoordinateMap_scalar D m σ f
  change (L.geometricScalarIso D m σ).hom ≫
    ((L.geometricComponentSpecIso D m).hom ≫
      Spec.map (CommRingCat.ofHom (L.splitComponentCoordinateMap D m).toRingHom)) =
    ((L.geometricComponentSpecIso D m).hom ≫
      Spec.map (CommRingCat.ofHom (L.splitComponentCoordinateMap D m).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (L.splitComponentScalarEquiv D m σ).toRingHom)
  rw [← Category.assoc, geometricComponentSpecIso_scalar,
    Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

/-- The tensor scalar family has the entire identity law. -/
theorem componentTensorScalarEquiv_refl (m : ℕ) :
    L.componentTensorScalarEquiv D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) =
      RingEquiv.refl _ := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  have hs : scalarAlgebraEquiv D (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) =
      (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[A] _) := by ext x; rfl
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : (L.geometricDilatationStage D m).carrier ≃ₐ[A] _)
    (scalarAlgebraEquiv D (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _))).toRingEquiv = _
  rw [hs, Algebra.TensorProduct.congr_refl]
  rfl

/-- Entire tensor scalar composition is covariant on ring coordinates. -/
theorem componentTensorScalarEquiv_trans (m : ℕ)
    (σ τ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.componentTensorScalarEquiv D m (σ.trans τ) =
      (L.componentTensorScalarEquiv D m σ).trans (L.componentTensorScalarEquiv D m τ) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  have hs : scalarAlgebraEquiv D (σ.trans τ) =
      (scalarAlgebraEquiv D σ).trans (scalarAlgebraEquiv D τ) := by ext x; rfl
  let e := (AlgEquiv.refl : (L.geometricDilatationStage D m).carrier ≃ₐ[A] _)
  have hr : e.trans e = e := by ext x; rfl
  change (Algebra.TensorProduct.congr e (scalarAlgebraEquiv D (σ.trans τ))).toRingEquiv = _
  rw [hs, ← hr, Algebra.TensorProduct.congr_trans]
  rfl

/-- True left Galois representation on same κ tensor algebra. -/
def componentTensorGaloisRepresentation (m : ℕ) :
    letI := L.geometricComponentRingKappaAlgebra D m
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →*
      (L.geometricComponentRing D m ≃ₐ[κ] L.geometricComponentRing D m) := by
  letI := L.geometricComponentRingKappaAlgebra D m
  exact {
    toFun := L.componentTensorScalarAlgEquiv D m
    map_one' := by
      apply AlgEquiv.ext
      intro x
      exact congrArg (fun f => f x) (L.componentTensorScalarEquiv_refl D m)
    map_mul' := fun σ τ => by
      apply AlgEquiv.ext
      intro x
      exact congrArg (fun f => f x) (L.componentTensorScalarEquiv_trans D m τ σ) }

end BasedLattice
end LocalDensityMass
