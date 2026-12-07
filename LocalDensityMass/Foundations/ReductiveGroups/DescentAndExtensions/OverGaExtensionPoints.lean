import LocalDensityMass.Foundations.Unipotence.GaExtensionDifference
import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.NaturalSectionCorrection

/-! # Compatible point data for an extension by the additive group (background for Milne 17.61)

Setting: affine group objects in `Over (Spec k)`. `R = k[X]` (`MonoidAlgebra k X`) carries a
`GrpObj` whose extracted comultiplication is the group-like one (`hΔ`), `S` is an `R`-algebra with
`GrpObj (affine S)`, the same structure map gives `projection X S : affine S ⟶ affine R` with
`IsMonHom`, and `i : Ga ⟶ affine S` is the kernel: `hk` is the pullback square of the unit.

* Ga points: `gaPt a = affineMap (aeval a)`, `gaVal`, both inverse laws; `gaPt_add` (the `GrpObj`
 law of `Ga` is addition, from `schemePointsMulEquiv` and `globalUnit_injective`); `gaPt_comp`.
* `projPt e = unitPt (coordinates (e ≫ projection))`; `projPt_mul` from `coordinates_mul` and `hΔ`;
 `projPt_eq_one_iff`.
* `kerHom` (`a ↦ gaPt a ≫ i`), injective by `hk.hom_ext`; `projPt_kerHom` from `kernel_identity`;
 `kerHom_cover` from `hk.lift`.
* `secPt s x = affineMap (algPt x) ≫ s` for ANY scheme section `s` (`s ≫ projection = 𝟙`), with
 `projPt_secPt` and `secPt_comp`.
* `toCompatibleExtension`: `CompatibleExtension k X χ` with `E A = (affine A ⟶ affine S)`,
 given the points-level conjugation law `hconj` of the extension (stated for all points `e`, not
 only for the section). Formula lemmas `toCompatibleExtension_E/σ/π/ι`.

Inputs not discharged here: the `GrpObj` on `affine k[X]` with `hΔ`, `hconj`, the section `s`
(`GaExtensionSection.schemeSection` is one choice under `Module.FaithfullyFlat R S`).
Everything lives in one universe `u` (`k`, `X`, `S` and the test algebras). No group-law splitting,
functor packaging or Borel-quotient instantiation is claimed. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.OverGaExtension

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [CommRing k]

local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

section GaPoints

variable {T : Type u} [CommRing T] [Algebra k T]

/-- The comparison of `T` with the global sections of `affine T`. -/
def globalUnit (T : Type u) [CommRing T] [Algebra k T] :
    T →ₐ[k] NaiveOrthogonal.globalRing (affine (A := k) T) :=
  NaiveOrthogonal.affineOverHomEquiv T (affine (A := k) T) (𝟙 _)

theorem affineOverHomEquiv_eq {C : Type u} [CommRing C] [Algebra k C]
    (p : affine (A := k) T ⟶ affine (A := k) C) :
    NaiveOrthogonal.affineOverHomEquiv C (affine (A := k) T) p =
      (globalUnit T).comp (coordinates C p) := by
  have h := NaiveOrthogonal.globalHomEquiv_spec_comp (affine (A := k) T).left
    (CommRingCat.of C) (CommRingCat.of T) (𝟙 _) (CommRingCat.ofHom (coordinates C p).toRingHom)
  rw [Category.id_comp] at h
  apply AlgHom.ext
  intro c
  conv_lhs => rw [← affineMap_coordinates C p]
  exact congrArg
    (fun ψ : CommRingCat.of C ⟶ NaiveOrthogonal.globalRing (affine (A := k) T) => ψ c) h

theorem globalUnit_injective : Function.Injective (globalUnit (k := k) T) := by
  have hx : ∀ t : T, globalUnit (k := k) T t = (Scheme.ΓSpecIso (CommRingCat.of T)).inv t := by
    intro t
    change (NaiveOrthogonal.globalHomEquiv _ (CommRingCat.of T) (𝟙 _)) t = _
    rw [NaiveOrthogonal.globalHomEquiv_eq]
    simp
  intro x y h
  rw [hx, hx] at h
  simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of T)).hom h

/-- The scalar value of a Ga point. -/
def gaVal (p : affine (A := k) T ⟶ AdditiveGroupScheme.object k) : T :=
  coordinates (AdditiveGroupScheme.Ring k) p (AdditiveGroupScheme.coordinate k)

/-- The Ga point of a scalar. -/
def gaPt (a : T) : affine (A := k) T ⟶ AdditiveGroupScheme.object k :=
  affineMap (AdditiveGroupScheme.represented.symm (Multiplicative.ofAdd a))

@[simp] theorem gaVal_gaPt (a : T) : gaVal (gaPt (k := k) a) = a := by
  simp [gaVal, gaPt, AdditiveGroupScheme.represented, AdditiveGroupScheme.coordinate]

@[simp] theorem gaPt_gaVal (p : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    gaPt (gaVal p) = p := by
  have : AdditiveGroupScheme.represented.symm (Multiplicative.ofAdd (gaVal p)) =
      coordinates (AdditiveGroupScheme.Ring k) p :=
    AdditiveGroupScheme.represented.symm_apply_apply _
  rw [gaPt, this, affineMap_coordinates]

theorem schemePoints_eq (p : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    (AdditiveGroupScheme.schemePointsMulEquiv k (affine (A := k) T) p).toAdd =
      globalUnit T (gaVal p) := by
  change (AdditiveGroupScheme.represented
    (NaiveOrthogonal.affineOverHomEquiv _ (affine (A := k) T) p)).toAdd = _
  rw [affineOverHomEquiv_eq]
  rfl

theorem gaVal_mul (p q : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    gaVal (p * q) = gaVal p + gaVal q := by
  apply globalUnit_injective (k := k)
  rw [map_add, ← schemePoints_eq, ← schemePoints_eq, ← schemePoints_eq]
  exact AdditiveGroupScheme.schemePoints_mul k _ p q

theorem gaPt_add (a b : T) : gaPt (k := k) (a + b) = gaPt a * gaPt b := by
  rw [← gaPt_gaVal (gaPt a * gaPt b), gaVal_mul, gaVal_gaPt, gaVal_gaPt]

theorem gaPt_zero : gaPt (k := k) (0 : T) = 1 := by
  have h := gaPt_add (k := k) (0 : T) 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem gaPt_injective : Function.Injective (gaPt (k := k) (T := T)) := fun a b h => by
  rw [← gaVal_gaPt (k := k) a, h, gaVal_gaPt]

theorem gaPt_comp {U : Type u} [CommRing U] [Algebra k U] (f : T →ₐ[k] U) (a : T) :
    affineMap f ≫ gaPt a = gaPt (f a) := by
  apply (coordinatesEquiv (A := k) (AdditiveGroupScheme.Ring k)).injective
  change coordinates _ (affineMap f ≫ gaPt a) = coordinates _ (gaPt (f a))
  rw [coordinates_comp, gaPt, gaPt, coordinates_affineMap, coordinates_affineMap]
  apply MvPolynomial.algHom_ext
  intro i
  simp [AdditiveGroupScheme.represented]

end GaPoints

section Extension

variable (X : Type u) [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupOver : Monoid X := CommMonoid.toMonoid

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (MonoidAlgebra k X) S]
  [IsScalarTower k (MonoidAlgebra k X) S]

/-- The same structure map as an affine projection (the body of `AffineGaExtensionDescent.projection`). -/
def projection : affine (A := k) S ⟶ affine (A := k) (MonoidAlgebra k X) :=
  affineMap (IsScalarTower.toAlgHom k (MonoidAlgebra k X) S)

variable [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj (affine (A := k) S)]
  [IsMonHom (projection (k := k) X S)]

variable {X S}

/-- The character of a point of `E`: the coordinates of its image in `D(X)`. -/
def projPt {A : Type u} [CommRing A] [Algebra k A] (e : affine (A := k) A ⟶ affine (A := k) S) :
    X →* Aˣ :=
  unitPt (coordinates (MonoidAlgebra k X) (e ≫ projection (k := k) X S))

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) X S)] in
theorem projPt_eq_iff {A : Type u} [CommRing A] [Algebra k A]
    (e e' : affine (A := k) A ⟶ affine (A := k) S) :
    projPt (X := X) e = projPt (X := X) e' ↔ e ≫ projection (k := k) X S = e' ≫ projection (k := k) X S := by
  constructor
  · intro h
    apply (coordinatesEquiv (A := k) (MonoidAlgebra k X)).injective
    change coordinates _ (e ≫ projection (k := k) X S) = coordinates _ (e' ≫ projection (k := k) X S)
    rw [← algPt_unitPt (coordinates _ (e ≫ projection (k := k) X S)),
      ← algPt_unitPt (coordinates _ (e' ≫ projection (k := k) X S))]
    exact congrArg algPt h
  · intro h
    rw [projPt, projPt, h]

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] in
theorem unitPt_convMul {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) :
    unitPt ((WithConv.toConv g * WithConv.toConv g').ofConv) = unitPt g * unitPt g' := by
  conv_lhs => rw [← algPt_unitPt g, ← algPt_unitPt g']
  rw [← algPt_mul, unitPt_algPt]

omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] in
theorem lift_comp_comul {A : Type u} [CommRing A] [Algebra k A]
    (g g' : MonoidAlgebra k X →ₐ[k] A) :
    (Algebra.TensorProduct.lift g g' (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k (MonoidAlgebra k X)) =
      (WithConv.toConv g * WithConv.toConv g').ofConv := by
  rw [AlgHom.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
    ← AlgHom.comp_assoc]
  congr 1
  apply Algebra.TensorProduct.ext
  · ext a; simp
  · ext a; simp

variable (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
  Bialgebra.comulAlgHom k (MonoidAlgebra k X))

include hΔ in
theorem projPt_mul {A : Type u} [CommRing A] [Algebra k A]
    (e e' : affine (A := k) A ⟶ affine (A := k) S) :
    projPt (X := X) (e * e') = projPt (X := X) e * projPt (X := X) e' := by
  rw [projPt, MonObj.mul_comp, coordinates_mul, hΔ, lift_comp_comul, unitPt_convMul]
  rfl

/-- The projection to `D(X)` on points, as a group homomorphism. -/
def projHom (A : Type u) [CommRing A] [Algebra k A] :
    (affine (A := k) A ⟶ affine (A := k) S) →* (X →* Aˣ) :=
  MonoidHom.mk' (projPt (X := X)) (projPt_mul hΔ)

theorem projHom_apply {A : Type u} [CommRing A] [Algebra k A]
    (e : affine (A := k) A ⟶ affine (A := k) S) : projHom hΔ A e = projPt (X := X) e := rfl

include hΔ in
/-- Identity compatibility, derived from multiplicativity (no counit input). -/
theorem projPt_one {A : Type u} [CommRing A] [Algebra k A] :
    projPt (X := X) (1 : affine (A := k) A ⟶ affine (A := k) S) = 1 :=
  (projHom hΔ A).map_one

include hΔ in
theorem projPt_eq_one_iff {A : Type u} [CommRing A] [Algebra k A]
    (e : affine (A := k) A ⟶ affine (A := k) S) :
    projPt (X := X) e = 1 ↔ e ≫ projection (k := k) X S = 1 := by
  rw [← projPt_one (S := S) hΔ, projPt_eq_iff, MonObj.one_comp]

variable (i : AdditiveGroupScheme.object k ⟶ affine (A := k) S) [IsMonHom i]

/-- The kernel inclusion on points: `a ↦ gaPt a ≫ i`. -/
def kerHom (A : Type u) [CommRing A] [Algebra k A] :
    Multiplicative A →* (affine (A := k) A ⟶ affine (A := k) S) :=
  MonoidHom.mk' (fun a : Multiplicative A => gaPt (k := k) (Multiplicative.toAdd a) ≫ i) (fun a b => by
    rw [toAdd_mul, gaPt_add, MonObj.mul_comp])

theorem kerHom_apply {A : Type u} [CommRing A] [Algebra k A] (a : A) :
    kerIncl (kerHom i A) a = gaPt a ≫ i := rfl

variable (hk : IsPullback i (toUnit _) (projection (k := k) X S) η[affine (A := k) (MonoidAlgebra k X)])

include hk in
omit [IsMonHom (projection (k := k) X S)] in
theorem kerHom_injective (A : Type u) [CommRing A] [Algebra k A] :
    Function.Injective (kerHom i A) := by
  intro a b h
  have h' : gaPt (k := k) (Multiplicative.toAdd a) = gaPt (k := k) (Multiplicative.toAdd b) :=
    hk.hom_ext h (Subsingleton.elim _ _)
  exact Multiplicative.toAdd.injective (gaPt_injective h')

include hΔ hk in
theorem projPt_kerHom {A : Type u} [CommRing A] [Algebra k A] (a : A) :
    projPt (X := X) (kerIncl (kerHom i A) a) = 1 := by
  rw [projPt_eq_one_iff hΔ, kerHom_apply, Category.assoc,
    GaExtensionDifference.kernel_identity (projection (k := k) X S) i hk, MonObj.comp_one]

include hΔ hk in
theorem kerHom_cover {A : Type u} [CommRing A] [Algebra k A]
    (e : affine (A := k) A ⟶ affine (A := k) S) (he : projPt (X := X) e = 1) :
    ∃ a : A, kerIncl (kerHom i A) a = e := by
  rw [projPt_eq_one_iff hΔ, Hom.one_def] at he
  refine ⟨gaVal (hk.lift e (toUnit _) he), ?_⟩
  rw [kerHom_apply, gaPt_gaVal, hk.lift_fst]

variable (s : affine (A := k) (MonoidAlgebra k X) ⟶ affine (A := k) S)
  (hs : s ≫ projection (k := k) X S = 𝟙 _)

/-- The same section `s` on points of `D(X)`. -/
def secPt {A : Type u} [CommRing A] [Algebra k A] (x : X →* Aˣ) :
    affine (A := k) A ⟶ affine (A := k) S :=
  affineMap (algPt (R := k) x) ≫ s

include hs in
omit [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) X S)] in
theorem projPt_secPt {A : Type u} [CommRing A] [Algebra k A] (x : X →* Aˣ) :
    projPt (X := X) (secPt s x) = x := by
  rw [projPt, secPt, Category.assoc, hs, Category.comp_id, coordinates_affineMap, unitPt_algPt]

omit [Algebra (MonoidAlgebra k X) S] [IsScalarTower k (MonoidAlgebra k X) S] [GrpObj (affine (A := k) (MonoidAlgebra k X))] [GrpObj (affine (A := k) S)] [IsMonHom (projection (k := k) X S)] in
theorem secPt_comp {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (x : X →* Aˣ) :
    affineMap f ≫ secPt s x = secPt s (mapPt f x) := by
  rw [secPt, secPt, ← Category.assoc, ← affineMap_comp, algPt_mapPt]

variable (χ : X)
  (hconj : ∀ (A : Type u) [CommRing A] [Algebra k A] (e : affine (A := k) A ⟶ affine (A := k) S)
    (a : A), e * kerIncl (kerHom i A) a * e⁻¹ = kerIncl (kerHom i A) ((projPt (X := X) e χ : A) * a))

/-- **section correction compatible extension data of the Over Ga-extension**: points
`E A = (affine A ⟶ affine S)` with the group law of `GrpObj`, maps `pointsMap`, kernel
`a ↦ gaPt a ≫ i`, projection `projPt`, and the same section `s` on points. -/
def toCompatibleExtension : CompatibleExtension k X χ where
  E A := affine (A := k) A ⟶ affine (A := k) S
  grp _ := inferInstance
  Emap f := pointsMap (A := k) S f
  «ι» A := kerHom i A
  π A := projHom hΔ A
  σ _ x := secPt s x
  «ι_injective» A := kerHom_injective i hk A
  «π_ι» _ a := projPt_kerHom hΔ i hk a
  π_σ _ x := projPt_secPt s hs x
  ker_cover _ e he := kerHom_cover hΔ i hk e he
  conj A x a := by
    change secPt s x * kerIncl (kerHom i A) a * (secPt s x)⁻¹ = _
    rw [hconj, projPt_secPt s hs]
  «ι_comp» f a := by
    change affineMap f ≫ (gaPt a ≫ i) = gaPt (f a) ≫ i
    rw [← Category.assoc, gaPt_comp]
  σ_comp f x := secPt_comp s f x

theorem toCompatibleExtension_E (A : CommAlgCat.{u} k) :
    (toCompatibleExtension hΔ i hk s hs χ hconj).E A = (affine (A := k) A ⟶ affine (A := k) S) :=
  rfl

theorem toCompatibleExtension_σ (A : CommAlgCat.{u} k) (x : X →* Aˣ) :
    (toCompatibleExtension hΔ i hk s hs χ hconj).σ A x = affineMap (algPt (R := k) x) ≫ s :=
  rfl

theorem toCompatibleExtension_π (A : CommAlgCat.{u} k) (e : affine (A := k) A ⟶ affine (A := k) S) :
    (toCompatibleExtension hΔ i hk s hs χ hconj).π A e =
      unitPt (coordinates (MonoidAlgebra k X) (e ≫ projection (k := k) X S)) :=
  rfl

theorem toCompatibleExtension_ι (A : CommAlgCat.{u} k) (a : A) :
    kerIncl ((toCompatibleExtension hΔ i hk s hs χ hconj).ι A) a = gaPt a ≫ i :=
  rfl

end Extension

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.OverGaExtension
