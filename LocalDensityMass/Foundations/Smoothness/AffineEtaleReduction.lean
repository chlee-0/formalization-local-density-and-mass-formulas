import LocalDensityMass.Foundations.GroupCentres.FullCenterEtalePoints

/-! Finite étale reductions of affine group schemes. The input is an
categorical group, including the first full-center dilatation. Tensor
algebras construct common lifts; equations use affine coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]

abbrev affine (T : Type u) [CommRing T] [Algebra A T] :
    Over (NaiveOrthogonal.Base (A := A)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A T)))

/-- The contravariant map of affine base schemes. -/
def affineMap {T U : Type u} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] (f : T →ₐ[A] U) : affine (A := A) U ⟶ affine (A := A) T :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A T)) =
      Spec.map (CommRingCat.ofHom (algebraMap A U))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact f.commutes a)

@[simp] theorem affineMap_comp {T U V : Type u} [CommRing T] [CommRing U] [CommRing V]
    [Algebra A T] [Algebra A U] [Algebra A V] (f : T →ₐ[A] U) (g : U →ₐ[A] V) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp]
  rfl

variable (R : Type u) [CommRing R] [Algebra A R]

/-- Fully faithful Spec identifies literal affine points with algebra maps. -/
def coordinates {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) R) : R →ₐ[A] T where
  __ := (Spec.preimage x.left).hom
  commutes' a := by
    have h : CommRingCat.ofHom (algebraMap A R) ≫ Spec.preimage x.left =
        CommRingCat.ofHom (algebraMap A T) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact Over.w x
    exact congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of T => f a) h

@[simp] theorem coordinates_affineMap {T : Type u} [CommRing T] [Algebra A T]
    (f : R →ₐ[A] T) : coordinates R (affineMap f) = f := by
  ext r
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of T => f r)
    (Spec.preimage_map (CommRingCat.ofHom f.toRingHom))

@[simp] theorem affineMap_coordinates {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) R) : affineMap (coordinates R x) = x := by
  apply Over.OverMorphism.ext
  exact Spec.map_preimage x.left

def coordinatesEquiv {T : Type u} [CommRing T] [Algebra A T] :
    (affine (A := A) T ⟶ affine (A := A) R) ≃ (R →ₐ[A] T) where
  toFun := coordinates R
  invFun := affineMap
  left_inv := affineMap_coordinates R
  right_inv := coordinates_affineMap R

@[simp] theorem coordinates_comp {T U : Type u} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] (f : T →ₐ[A] U) (x : affine (A := A) T ⟶ affine (A := A) R) :
    coordinates R (affineMap f ≫ x) = f.comp (coordinates R x) := by
  apply (coordinatesEquiv R).symm.injective
  simp only [coordinatesEquiv, Equiv.coe_fn_symm_mk, affineMap_coordinates, affineMap_comp]

attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]

/-- Pullback of group-valued points along the literal scalar algebra map. -/
def pointsMap {T U : Type u} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] (f : T →ₐ[A] U) :
    (affine (A := A) T ⟶ affine (A := A) R) →* (affine (A := A) U ⟶ affine (A := A) R) where
  toFun x := affineMap f ≫ x
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

/-- Coordinate operations are extracted from the group diagrams. -/
def counit : R →ₐ[A] A := coordinates R (1 : affine (A := A) A ⟶ affine (A := A) R)

def coinverse : R →ₐ[A] R := coordinates R ((𝟙 (affine (A := A) R))⁻¹)

def comultiplication : R →ₐ[A] R ⊗[A] R := coordinates R
  (affineMap Algebra.TensorProduct.includeLeft * affineMap Algebra.TensorProduct.includeRight)

/-- Every affine scalar point has the extracted literal identity coordinates. -/
theorem coordinates_one {T : Type u} [CommRing T] [Algebra A T] :
    coordinates R (1 : affine (A := A) T ⟶ affine (A := A) R) =
      (Algebra.ofId A T).comp (counit (A := A) R) := by
  rw [← (pointsMap R (Algebra.ofId A T)).map_one]
  exact coordinates_comp R (Algebra.ofId A T) (1 : affine (A := A) A ⟶ affine (A := A) R)

/-- Every affine scalar point has the extracted literal inverse coordinates. -/
theorem coordinates_inv {T : Type u} [CommRing T] [Algebra A T]
    (x : affine (A := A) T ⟶ affine (A := A) R) :
    coordinates R x⁻¹ = (coordinates R x).comp (coinverse (A := A) R) := by
  have h := (pointsMap R (coordinates R x)).map_inv (𝟙 (affine (A := A) R))
  have hx : pointsMap R (coordinates R x) (𝟙 (affine (A := A) R)) = x := by
    change affineMap (coordinates R x) ≫ 𝟙 _ = x
    rw [Category.comp_id, affineMap_coordinates]
  have hh : pointsMap R (coordinates R x) ((𝟙 (affine (A := A) R))⁻¹) = x⁻¹ :=
    h.trans (congrArg Inv.inv hx)
  exact (congrArg (coordinates R) hh).symm.trans
    (coordinates_comp R (coordinates R x) ((𝟙 (affine (A := A) R))⁻¹))

/-- The tensor coordinate product is the categorical group product over every algebra. -/
theorem coordinates_mul {T : Type u} [CommRing T] [Algebra A T]
    (x y : affine (A := A) T ⟶ affine (A := A) R) :
    coordinates R (x * y) =
      (Algebra.TensorProduct.lift (coordinates R x) (coordinates R y)
        (fun _ _ => Commute.all _ _)).comp (comultiplication (A := A) R) := by
  let φ := Algebra.TensorProduct.lift (coordinates R x) (coordinates R y)
    (fun _ _ => Commute.all _ _)
  have hx : φ.comp Algebra.TensorProduct.includeLeft = coordinates R x := by ext r; simp [φ]
  have hy : φ.comp Algebra.TensorProduct.includeRight = coordinates R y := by ext r; simp [φ]
  have h : pointsMap R φ
      (affineMap Algebra.TensorProduct.includeLeft * affineMap Algebra.TensorProduct.includeRight) =
      x * y := by
    rw [map_mul]
    congr 1
    · change affineMap φ ≫ affineMap Algebra.TensorProduct.includeLeft = x
      rw [← affineMap_comp, hx, affineMap_coordinates]
    · change affineMap φ ≫ affineMap Algebra.TensorProduct.includeRight = y
      rw [← affineMap_comp, hy, affineMap_coordinates]
  exact (congrArg (coordinates R) h).symm.trans
    (coordinates_comp (T := R ⊗[A] R) (U := T) R φ
      (affineMap (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] R) *
        affineMap (Algebra.TensorProduct.includeRight : R →ₐ[A] R ⊗[A] R)))

variable (K : Type u) [Field K] [Algebra A K]
/-- Finite étale algebra and point of the given affine group. -/
structure Lift where
  O : Type u
  ring : CommRing O
  algebra : Algebra A O
  finite : Module.Finite A O
  etale : Algebra.Etale A O
  reduction : O →ₐ[A] K
  point : affine (A := A) O ⟶ affine (A := A) R
attribute [instance] Lift.ring Lift.algebra Lift.finite Lift.etale

def Lift.reduce (x : Lift (A := A) R K) : affine (A := A) K ⟶ affine (A := A) R := pointsMap R x.reduction x.point

def identityLift : Lift (A := A) R K where
  O := A
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  etale := inferInstance
  reduction := Algebra.ofId A K
  point := 1

@[simp] theorem identityLift_reduce : (identityLift (A := A) R K).reduce R = 1 :=
  (pointsMap R (Algebra.ofId A K)).map_one

def Lift.inverse (x : Lift (A := A) R K) : Lift (A := A) R K := {x with point := x.point⁻¹}

@[simp] theorem Lift.inverse_reduce (x : Lift (A := A) R K) :
    (x.inverse R).reduce R = (x.reduce R)⁻¹ := (pointsMap R x.reduction).map_inv x.point

/-- The tensor product supplies a common finite étale lift. -/
def Lift.product (x y : Lift (A := A) R K) : Lift (A := A) R K where
  O := x.O ⊗[A] y.O
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  etale := Algebra.Etale.comp A x.O (x.O ⊗[A] y.O)
  reduction := Algebra.TensorProduct.lift x.reduction y.reduction (fun _ _ => Commute.all _ _)
  point := pointsMap R Algebra.TensorProduct.includeLeft x.point *
    pointsMap R Algebra.TensorProduct.includeRight y.point

@[simp] theorem Lift.product_reduce (x y : Lift (A := A) R K) :
    (x.product R K y).reduce R = x.reduce R * y.reduce R := by
  dsimp only [Lift.reduce, Lift.product]
  rw [map_mul]
  congr 1
  · change affineMap _ ≫ (affineMap _ ≫ x.point) = affineMap x.reduction ≫ x.point
    rw [← Category.assoc, ← affineMap_comp]
    congr 1
    congr 1
    ext r
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · change affineMap _ ≫ (affineMap _ ≫ y.point) = affineMap y.reduction ≫ y.point
    rw [← Category.assoc, ← affineMap_comp]
    congr 1
    congr 1
    ext r
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- The entire finite étale reduction family is a subgroup. -/
def subgroup : Subgroup (affine (A := A) K ⟶ affine (A := A) R) where
  carrier := {y | ∃ x : Lift (A := A) R K, x.reduce R = y}
  one_mem' := ⟨identityLift (A := A) R K, identityLift_reduce R K⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x.product R K y, x.product_reduce R K y⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.inverse R, x.inverse_reduce R⟩

abbrev FiberRing := K ⊗[A] R

def evaluation (x : Lift (A := A) R K) : FiberRing (A := A) R K →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) (coordinates R (x.reduce R))
    (fun _ _ => Commute.all _ _)

@[simp] theorem evaluation_tmul (x : Lift (A := A) R K) (k : K) (r : R) :
    evaluation (A := A) R K x (k ⊗ₜ[A] r) = k * x.reduction (coordinates R x.point r) := by
  simp only [evaluation, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
    Lift.reduce, pointsMap, MonoidHom.coe_mk, OneHom.coe_mk, coordinates_comp, AlgHom.comp_apply]

/-- Literal scalar-field evaluation kernels, ready for subsequent center formation. -/
def ideal : Ideal (FiberRing (A := A) R K) := ⨅ x : Lift (A := A) R K, RingHom.ker (evaluation (A := A) R K x)

@[simp] theorem mem_ideal (r : FiberRing (A := A) R K) :
    r ∈ ideal (A := A) R K ↔ ∀ x : Lift (A := A) R K, evaluation (A := A) R K x r = 0 := by
  simp [ideal, RingHom.mem_ker]

theorem ideal_isRadical : (ideal (A := A) R K).IsRadical := by
  apply Ideal.isRadical_iInf
  intro x
  rw [RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

abbrev CenterRing := FiberRing (A := A) R K ⧸ ideal (A := A) R K

def centerPoint (x : Lift (A := A) R K) : CenterRing (A := A) R K →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (evaluation (A := A) R K x) (fun _ hr => (mem_ideal (A := A) R K _).mp hr x)

instance centerReduced : IsReduced (CenterRing (A := A) R K) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (ideal_isRadical (A := A) R K)

instance centerNontrivial : Nontrivial (CenterRing (A := A) R K) :=
  (centerPoint (A := A) R K (identityLift (A := A) R K)).toRingHom.domain_nontrivial

instance centerFiniteType [Algebra.FiniteType A R] : Algebra.FiniteType K (CenterRing (A := A) R K) :=
  inferInstance

/-- Separation follows from the defining ideal, without a certificate. -/
theorem centerPoint_separates (c : CenterRing (A := A) R K)
    (hc : ∀ x : Lift (A := A) R K, centerPoint (A := A) R K x c = 0) : c = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_ideal (A := A) R K r).mpr hc)

/-- Pairwise scalar evaluations detect tensors over the same scalar field. -/
theorem centerTensor_separates (z : CenterRing (A := A) R K ⊗[K] CenterRing (A := A) R K)
    (hz : ∀ x y : Lift (A := A) R K, Algebra.TensorProduct.lift
      (centerPoint R K x) (centerPoint R K y) (fun _ _ => Commute.all _ _) z = 0) :
    z = 0 := tensor_zero_of_evaluations (centerPoint (A := A) R K)
      (centerPoint_separates R K) z hz

end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
  (hk : Function.Surjective (algebraMap A k)) (π : A)
  (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
attribute [local instance] Over.cartesianMonoidalCategory

local instance nextCoordinateCommRing : CommRing (Ring H F k K π) :=
  Ideal.Quotient.commRing _

/-- The next full family uses the group on the same first saturated ring. -/
def nextReductionSubgroup :
    letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
    Subgroup (AffineEtaleReduction.affine (A := A) K ⟶
      AffineEtaleReduction.affine (A := A) (Ring H F k K π)) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.subgroup (Ring H F k K π) K

/-- Its equations are next-stage evaluations, with no center certificate. -/
abbrev nextCenterRing : Type u := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
  exact AffineEtaleReduction.CenterRing (A := A) (Ring H F k K π) K

/-- The next geometric quotient is reduced, nonzero and finite type. -/
theorem nextCenter_facts :
    IsReduced (nextCenterRing H F k K hk π hker hπ) ∧
    Nontrivial (nextCenterRing H F k K hk π hker hπ) ∧
    Algebra.FiniteType K (nextCenterRing H F k K hk π hker hπ) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := A) (Ring H F k K π)) :=
      groupObject H F k K hk π hker hπ
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
