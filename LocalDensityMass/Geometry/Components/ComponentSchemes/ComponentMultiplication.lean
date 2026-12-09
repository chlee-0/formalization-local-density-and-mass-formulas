import LocalDensityMass.Geometry.Components.RationalDescent.ComponentProductScalarRecovery
import LocalDensityMass.Foundations.FlatDescent.ScalarRecovery

/-! Descended component comultiplication on same invariant κ-algebra.
The full group object/source operation diagrams are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.ComponentProductScalar
universe u
/-- The whole generic lift commutes with its injective coordinate map. -/
theorem liftThrough_comp {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T]
    (i : S →ₐ[k] T) (hi : Function.Injective i) (f : R →ₐ[k] T)
    (h : ∀ r, ∃ s, i s = f r) : i.comp (liftThrough i hi f h) = f := by
  apply AlgHom.ext
  intro r
  exact liftThrough_apply i hi f h r
end LocalDensityMass.ComponentProductScalar

namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Multiplication of old classes, from same component group. -/
def componentMulClass (m : ℕ) (c d : L.geometricComponents D m) :
    L.geometricComponents D m := by
  letI := L.geometricGroupObject D m
  let e := L.componentClassesEquiv D m
  exact e (e.symm c * e.symm d)

/-- Scalar multiplicativity supplies whole class-product naturality. -/
theorem componentMulClass_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c d : L.geometricComponents D m) :
    L.componentMulClass D m (L.scalarComponentEquiv D m σ c)
      (L.scalarComponentEquiv D m σ d) =
    L.scalarComponentEquiv D m σ (L.componentMulClass D m c d) := by
  letI := L.geometricGroupObject D m
  obtain ⟨g,rfl⟩ := (L.componentClassesEquiv D m).surjective c
  obtain ⟨h,rfl⟩ := (L.componentClassesEquiv D m).surjective d
  simp only [componentMulClass, ← scalarComponentGroupEquiv_classes,
    Equiv.symm_apply_apply]
  exact congrArg (L.componentClassesEquiv D m)
    ((L.scalarComponentMulEquiv D m σ).map_mul g h).symm

/-- Product scalar recovery derives from same one-factor recovery. -/
def componentProductScalarEquiv (m : ℕ) :
    AlgebraicClosure κ ⊗[κ] (L.invariantComponentAlgebra D m ⊗[κ]
      L.invariantComponentAlgebra D m) ≃ₐ[AlgebraicClosure κ]
        (L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ) := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  exact ComponentProductScalar.fieldEquiv (L.invariantScalarExtensionEquiv D m)

/-- Every product pure tensor coefficient retains both invariant functions. -/
theorem componentProductScalarEquiv_tmul (m : ℕ) (a : AlgebraicClosure κ)
    (f g : L.invariantComponentAlgebra D m) (c d : L.geometricComponents D m) :
    L.componentProductScalarEquiv D m (a ⊗ₜ[κ] (f ⊗ₜ[κ] g)) (c,d) =
      a * f.val c * g.val d := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  change ComponentProductScalar.fieldEquiv (L.invariantScalarExtensionEquiv D m)
    (a ⊗ₜ[κ] (f ⊗ₜ[κ] g)) (c,d) = _
  rw [ComponentProductScalar.fieldEquiv_tmul, invariantScalarExtensionEquiv_tmul,
    invariantScalarExtensionEquiv_tmul, one_mul, one_mul]

/-- Entire product scalar conjugacy keeps the old-class convention. -/
theorem componentProductScalarEquiv_scalar (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (z : AlgebraicClosure κ ⊗[κ] (L.invariantComponentAlgebra D m ⊗[κ]
      L.invariantComponentAlgebra D m)) (c d : L.geometricComponents D m) :
    L.componentProductScalarEquiv D m (TensorFixedScalar.scalarEquiv (S := (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)) σ z) (c,d) =
      σ (L.componentProductScalarEquiv D m z
        (L.scalarComponentEquiv D m σ c, L.scalarComponentEquiv D m σ d)) := by
  classical
  letI := L.geometricComponents_finite D m
  letI := Fintype.ofFinite (L.geometricComponents D m)
  apply ComponentProductScalar.fieldEquiv_scalar
  intro f c
  rw [invariantScalarExtensionEquiv_tmul, invariantScalarExtensionEquiv_tmul,
    one_mul, one_mul]
  exact congrFun (f.property σ) c

/-- Literal product coefficient embedding, whose injectivity is derived. -/
def componentProductCoordinateMap (m : ℕ) :
    (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) →ₐ[κ]
      (L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ) :=
  ((L.componentProductScalarEquiv D m).restrictScalars κ).toAlgHom.comp
    Algebra.TensorProduct.includeRight

theorem componentProductCoordinateMap_injective (m : ℕ) :
    Function.Injective (L.componentProductCoordinateMap D m) :=
  (L.componentProductScalarEquiv D m).injective.comp (TensorFixedScalar.includeRight_injective (k := κ) (K := AlgebraicClosure κ) (S := (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)))

/-- Literal split comultiplication f(c,d)=f(c*d), with all algebra laws. -/
def splitComponentComultiplication (m : ℕ) :
    L.splitComponentAlgebra D m →ₐ[κ]
      (L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ) where
  toFun f c := f (L.componentMulClass D m c.1 c.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Invariant class-product coefficients have real product-tensor preimages.
They follow from whole scalar conjugacy and proved fixed tensor descent. -/
theorem invariantComponentProduct_preimage (m : ℕ)
    (f : L.invariantComponentAlgebra D m) :
    ∃ w, L.componentProductCoordinateMap D m w =
      L.splitComponentComultiplication D m f.val := by
  let e := L.componentProductScalarEquiv D m
  let y := L.splitComponentComultiplication D m f.val
  have hfix (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
      TensorFixedScalar.scalarEquiv (S := (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)) σ (e.symm y) = e.symm y := by
    apply e.injective
    funext p
    rcases p with ⟨c,d⟩
    rw [componentProductScalarEquiv_scalar, e.apply_symm_apply]
    change σ (f.val (L.componentMulClass D m
      (L.scalarComponentEquiv D m σ c) (L.scalarComponentEquiv D m σ d))) =
        f.val (L.componentMulClass D m c d)
    rw [componentMulClass_scalar]
    exact congrFun (f.property σ) (L.componentMulClass D m c d)
  obtain ⟨w, hw⟩ := TensorFixedScalar.fixed_tensor_exists (S := (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m)) (e.symm y) hfix
  exact ⟨w, (congrArg e hw).trans (e.apply_symm_apply y)⟩

/-- Descended κ-comultiplication on same B, from internally proved
full product-tensor preimages. No multiplication or descent certificate. -/
def invariantComponentComultiplication (m : ℕ) :
    L.invariantComponentAlgebra D m →ₐ[κ]
      (L.invariantComponentAlgebra D m ⊗[κ] L.invariantComponentAlgebra D m) := by
  let B := L.invariantComponentAlgebra D m
  let S := B ⊗[κ] B
  let T := L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ
  let i : S →ₐ[κ] T := L.componentProductCoordinateMap D m
  let f : B →ₐ[κ] T :=
    (L.splitComponentComultiplication D m).comp (L.invariantComponentAlgebra D m).val
  exact ComponentProductScalar.liftThrough (k := κ) (R := B) (S := S) (T := T) i
    (L.componentProductCoordinateMap_injective D m) f
    (L.invariantComponentProduct_preimage D m)

/-- Entire descended comultiplication retains the split map. -/
theorem invariantComponentComultiplication_coordinates (m : ℕ) :
    (L.componentProductCoordinateMap D m).comp
      (L.invariantComponentComultiplication D m) =
    (L.splitComponentComultiplication D m).comp (L.invariantComponentAlgebra D m).val := by
  let B := L.invariantComponentAlgebra D m
  let S := B ⊗[κ] B
  let T := L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ
  let i : S →ₐ[κ] T := L.componentProductCoordinateMap D m
  let f : B →ₐ[κ] T :=
    (L.splitComponentComultiplication D m).comp (L.invariantComponentAlgebra D m).val
  let hi : Function.Injective i := L.componentProductCoordinateMap_injective D m
  let hp : ∀ b : B, ∃ s : S, i s = f b := L.invariantComponentProduct_preimage D m
  have h := ComponentProductScalar.liftThrough_comp (k := κ) (R := B) (S := S) (T := T)
    i hi f hp
  dsimp only [invariantComponentComultiplication]
  exact h

/-- ALL group-product coefficients, not finite-point-only detection. -/
theorem invariantComponentComultiplication_coefficient (m : ℕ)
    (f : L.invariantComponentAlgebra D m) (c d : L.geometricComponents D m) :
    L.componentProductCoordinateMap D m (L.invariantComponentComultiplication D m f) (c,d) =
      f.val (L.componentMulClass D m c d) :=
  congrFun (congrArg (fun g => g f) (L.invariantComponentComultiplication_coordinates D m)) (c,d)

/-- Entire K scalar-extension square of descended multiplication. -/
theorem invariantComponentComultiplication_scalarSquare (m : ℕ)
    (z : AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m) (c d : L.geometricComponents D m) :
    L.componentProductScalarEquiv D m
      (Algebra.TensorProduct.map (AlgHom.id κ (AlgebraicClosure κ))
        (L.invariantComponentComultiplication D m) z) (c,d) =
    L.invariantScalarExtensionEquiv D m z (L.componentMulClass D m c d) := by
  let B := L.invariantComponentAlgebra D m
  let S := B ⊗[κ] B
  let C := L.geometricComponents D m × L.geometricComponents D m
  let e : AlgebraicClosure κ ⊗[κ] S ≃ₐ[AlgebraicClosure κ] (C → AlgebraicClosure κ) :=
    L.componentProductScalarEquiv D m
  let e' : AlgebraicClosure κ ⊗[κ] B ≃ₐ[AlgebraicClosure κ]
      (L.geometricComponents D m → AlgebraicClosure κ) :=
    L.invariantScalarExtensionEquiv D m
  let δ : B →ₐ[κ] S := L.invariantComponentComultiplication D m
  let t : C → L.geometricComponents D m := fun p => L.componentMulClass D m p.1 p.2
  have h (f : B) (p : C) : e (1 ⊗ₜ[κ] δ f) p = e' (1 ⊗ₜ[κ] f) (t p) := by
    rcases p with ⟨c,d⟩
    have hl : e (1 ⊗ₜ[κ] δ f) (c,d) = f.val (L.componentMulClass D m c d) :=
      L.invariantComponentComultiplication_coefficient D m f c d
    have hr : e' (1 ⊗ₜ[κ] f) (t (c,d)) = f.val (L.componentMulClass D m c d) :=
      (L.invariantScalarExtensionEquiv_tmul D m 1 f (t (c,d))).trans (one_mul _)
    exact hl.trans hr.symm
  exact ComponentProductScalar.tensorExtension_square (k := κ) (K := AlgebraicClosure κ)
    (B := B) (C := C) (S := S) (D := L.geometricComponents D m) e e' δ t h z (c,d)

/-- Target-product scheme with κ projections. -/
def invariantComponentProductScheme (m : ℕ) : Scheme :=
  CategoryTheory.Limits.pullback (L.invariantComponentProjection D m)
    (L.invariantComponentProjection D m)

/-- Constructed target multiplication scheme morphism from same δ. -/
def invariantComponentMultiplication (m : ℕ) :
    L.invariantComponentProductScheme D m ⟶ L.invariantComponentScheme D m :=
  (pullbackSpecIso κ (L.invariantComponentAlgebra D m)
    (L.invariantComponentAlgebra D m)).hom ≫
      Spec.map (CommRingCat.ofHom (L.invariantComponentComultiplication D m).toRingHom)

/-- The multiplication preserves the entire κ projection. -/
theorem invariantComponentMultiplication_structure (m : ℕ) :
    L.invariantComponentMultiplication D m ≫ L.invariantComponentProjection D m =
      CategoryTheory.Limits.pullback.fst (L.invariantComponentProjection D m) (L.invariantComponentProjection D m) ≫ L.invariantComponentProjection D m := by
  let B := L.invariantComponentAlgebra D m
  let S := B ⊗[κ] B
  let dr : B →+* S := (L.invariantComponentComultiplication D m).toRingHom
  let il : B →+* S :=
    (Algebra.TensorProduct.includeLeft (R := κ) (S := κ) (A := B) (B := B)).toRingHom
  let d : CommRingCat.of B ⟶ CommRingCat.of S := CommRingCat.ofHom dr
  let l : CommRingCat.of B ⟶ CommRingCat.of S := CommRingCat.ofHom il
  let k : CommRingCat.of κ ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap κ B)
  let c := (pullbackSpecIso κ B B).hom
  let p := L.invariantComponentProjection D m
  have h : dr.comp (algebraMap κ B) = il.comp (algebraMap κ B) := by
    apply RingHom.ext
    intro a
    exact ((L.invariantComponentComultiplication D m).commutes a).trans
      ((Algebra.TensorProduct.includeLeft (R := κ) (S := κ) (A := B) (B := B)).commutes a).symm
  have hr : k ≫ d = k ≫ l := congrArg CommRingCat.ofHom h
  have he : Spec.map d ≫ p = Spec.map l ≫ p :=
    (Spec.map_comp k d).symm.trans
      ((congrArg (fun f => Spec.map f) hr).trans (Spec.map_comp k l))
  have hc : c ≫ Spec.map l = CategoryTheory.Limits.pullback.fst p p :=
    pullbackSpecIso_hom_fst κ B B
  exact (Category.assoc c (Spec.map d) p).trans
    ((congrArg (fun f => c ≫ f) he).trans
      ((Category.assoc c (Spec.map l) p).symm.trans (congrArg (fun f => f ≫ p) hc)))

/-- The whole second κ projection gives the same structure map. -/
theorem invariantComponentMultiplication_structure_snd (m : ℕ) :
    L.invariantComponentMultiplication D m ≫ L.invariantComponentProjection D m =
      CategoryTheory.Limits.pullback.snd (L.invariantComponentProjection D m) (L.invariantComponentProjection D m) ≫ L.invariantComponentProjection D m := by
  rw [invariantComponentMultiplication_structure]
  exact CategoryTheory.Limits.pullback.condition

/-- An Over-κ multiplication map on the target product. -/
def invariantComponentMultiplicationOver (m : ℕ) :
    Over.mk (CategoryTheory.Limits.pullback.fst (L.invariantComponentProjection D m) (L.invariantComponentProjection D m) ≫ L.invariantComponentProjection D m) ⟶
      Over.mk (L.invariantComponentProjection D m) :=
  Over.homMk (L.invariantComponentMultiplication D m)
    (L.invariantComponentMultiplication_structure D m)

/-- Same split function comultiplication keeps the full geometric field. -/
def splitComponentComultiplicationField (m : ℕ) :
    L.splitComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      (L.geometricComponents D m × L.geometricComponents D m → AlgebraicClosure κ) where
  toFun f c := f (L.componentMulClass D m c.1 c.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- K-linear scalar extension of same descended κ-comultiplication. -/
def invariantComponentComultiplicationBaseChange (m : ℕ) :
    AlgebraicClosure κ ⊗[κ] L.invariantComponentAlgebra D m →ₐ[AlgebraicClosure κ]
      AlgebraicClosure κ ⊗[κ] (L.invariantComponentAlgebra D m ⊗[κ]
        L.invariantComponentAlgebra D m) :=
  Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure κ) (AlgebraicClosure κ))
    (L.invariantComponentComultiplication D m)

/-- Entire true K-algebra diagram retains all group-product coordinates. -/
theorem invariantComponentComultiplication_fieldSquare (m : ℕ) :
    (L.componentProductScalarEquiv D m).toAlgHom.comp
      (L.invariantComponentComultiplicationBaseChange D m) =
    (L.splitComponentComultiplicationField D m).comp
      (L.invariantScalarExtensionEquiv D m).toAlgHom := by
  apply AlgHom.ext
  intro z
  funext p
  rcases p with ⟨c,d⟩
  exact L.invariantComponentComultiplication_scalarSquare D m z c d

end LocalDensityMass.BasedLattice
