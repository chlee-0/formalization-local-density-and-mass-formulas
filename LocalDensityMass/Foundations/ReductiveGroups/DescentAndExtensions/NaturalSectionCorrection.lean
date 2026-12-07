import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalizableTwoCocyclePoints
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TwistedSectionDefect
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! # Compatible correction of a natural section of an extension (background for Milne 17.61)

Points of the diagonalizable group `D(X) = Spec R[X]` (`X` a commutative group) with values in a
commutative `R`-algebra `A` are taken as unit-valued characters `X →* Aˣ`; they correspond to all
algebra points `R[X] →ₐ[R] A` (`algPt`, `unitPt`, both round trips), with the pointwise product
matching the convolution product and post-composition matching `Units.map`.

`CompatibleExtension R X χ` bundles, over all value algebras `A : CommAlgCat.{max u v} R`, groups
`E A` with compatible maps `Emap` (no functor laws are assumed), an injective kernel inclusion
`ι : Ga → E`, a projection `π : E → D`, and a SUPPLIED compatible set-section `σ` with `π ∘ σ = id`,
kernel coverage and conjugation through the unit `x χ`.

* `defect_naturality`: the left defect `c_A` (chosen per algebra) is compatible with all maps.
* `defect_eq_pairEval`: `c_A x y = pairEval x y F` with `F` the defect at the universal pair.
* `univDefect_cocycle`: the pointwise two-cocycle theorem premise holds for every algebra point (via `unitPt`/`algPt`).
* `naturalSection`: the negative-left correction `x ↦ ι(-x(q)) σ x` with the same
 `q = twoCocycleSection F` (pointwise two-cocycle theorem) is a compatible family of group-hom sections of `π`
 (`π_naturalSection`, `naturalSection_comp`).

Scope: this is the compatible-family CORE. `Emap` carries no functor laws, so no group-valued
functor or categorical natural transformation is claimed; packaging for an `CommAlgCat R ⥤ Grp` is left open.

The universe of value algebras is `max u v`, which contains `R[X × X]` and `R[X × X × X]`; no
claim is made for other universes. Value algebras may be nonreduced. This is not yet a scheme or
Hopf section: identifying `E`, `D`, `Ga` with representable functors is a separate comparison.
-/

open MonoidAlgebra

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v

variable {R : Type u} {X : Type v} [CommRing R]

section Points

variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

section Monoid

variable [CommMonoid X]

/-- The algebra point of a unit-valued character. -/
noncomputable def algPt (x : X →* Aˣ) : MonoidAlgebra R X →ₐ[R] A :=
  lift R A X ((Units.coeHom A).comp x)

@[simp] theorem algPt_of (x : X →* Aˣ) (g : X) : algPt (R := R) x (of R X g) = (x g : A) := by
  rw [algPt, lift_of]
  rfl

/-- Pointwise product of characters is the convolution product of algebra points. -/
theorem algPt_mul (x y : X →* Aˣ) :
    algPt (R := R) (x * y) =
      (WithConv.toConv (algPt (R := R) x) * WithConv.toConv (algPt (R := R) y)).ofConv := by
  apply (lift R A X).symm.injective
  ext g
  rw [lift_symm_apply, lift_symm_apply, ← of_apply, convMul_of, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv, algPt_of, algPt_of, algPt_of, MonoidHom.mul_apply, Units.val_mul]

/-- Post-composition of an algebra point by an algebra map. -/
noncomputable def mapPt (f : A →ₐ[R] B) (x : X →* Aˣ) : X →* Bˣ :=
  (Units.map (f : A →* B)).comp x

@[simp] theorem coe_mapPt (f : A →ₐ[R] B) (x : X →* Aˣ) (g : X) :
    ((mapPt f x g : Bˣ) : B) = f (x g) := by
  simp [mapPt]

theorem algPt_mapPt (f : A →ₐ[R] B) (x : X →* Aˣ) :
    algPt (R := R) (mapPt f x) = f.comp (algPt x) := by
  apply (lift R B X).symm.injective
  ext g
  simp [algPt]

theorem mapPt_mul (f : A →ₐ[R] B) (x y : X →* Aˣ) :
    mapPt f (x * y) = mapPt f x * mapPt f y := by
  ext g
  simp

end Monoid

section Group

variable [CommGroup X]

/-- Elaborate `Monoid X` through `CommMonoid` so that types agree with the `CommMonoid` statements
of pointwise two-cocycle theorem and `algPt` (avoids an expensive instance-path unification). -/
local instance (priority := 10000) monoidOfCommGroupPoints : Monoid X := CommMonoid.toMonoid

/-- The unit-valued character of an algebra point. -/
noncomputable def unitPt (g : MonoidAlgebra R X →ₐ[R] A) : X →* Aˣ :=
  ((g : MonoidAlgebra R X →* A).comp (of R X)).toHomUnits

@[simp] theorem coe_unitPt (g : MonoidAlgebra R X →ₐ[R] A) (x : X) :
    ((unitPt g x : Aˣ) : A) = g (of R X x) := by
  simp [unitPt]

theorem algPt_unitPt (g : MonoidAlgebra R X →ₐ[R] A) : algPt (unitPt g) = g := by
  apply (lift R A X).symm.injective
  ext x
  simp [algPt]

theorem unitPt_algPt (x : X →* Aˣ) : unitPt (algPt (R := R) x) = x := by
  ext g
  rw [coe_unitPt, algPt_of]

end Group

end Points

variable [CommGroup X]

/-- The monoid structure underlying the commutative group X. -/
local instance (priority := 10000) monoidOfCommGroupMain : Monoid X := CommMonoid.toMonoid

/-- The action of a character on `A` through the unit `x χ`: `x • a = (x χ : A) * a`. -/
noncomputable abbrev charAction (χ : X) (A : Type*) [CommRing A] : DistribMulAction (X →* Aˣ) A :=
  DistribMulAction.compHom A (MonoidHom.eval χ)

theorem charAction_smul (χ : X) {A : Type*} [CommRing A] (x : X →* Aˣ) (a : A) :
    (charAction χ A).toSMul.smul x a = (x χ : A) * a := rfl

/-- **Compatible extension data** over all value algebras `A : CommAlgCat.{max u v} R`: groups
`E A` with compatible maps (no functor laws), an injective kernel inclusion of `Ga`, a projection
to the character group `X →* Aˣ`, and a SUPPLIED compatible set-section `σ`, with kernel
coverage and conjugation through the unit `x χ`. -/
structure CompatibleExtension (R : Type u) [CommRing R] (X : Type v) [CommGroup X] (χ : X) where
  /-- The groups of points. -/
  E : CommAlgCat.{max u v} R → Type (max u v)
  [grp : ∀ A, Group (E A)]
  /-- The maps along algebra maps. -/
  Emap : ∀ {A B : CommAlgCat.{max u v} R}, (A →ₐ[R] B) → E A →* E B
  /-- The kernel inclusion of `Ga`. -/
  ι : ∀ A : CommAlgCat.{max u v} R, Multiplicative A →* E A
  /-- The projection to `D(X)`. -/
  π : ∀ A : CommAlgCat.{max u v} R, E A →* (X →* Aˣ)
  /-- The supplied set-section. -/
  σ : ∀ A : CommAlgCat.{max u v} R, (X →* Aˣ) → E A
  ι_injective : ∀ A : CommAlgCat.{max u v} R, Function.Injective (ι A)
  π_ι : ∀ (A : CommAlgCat.{max u v} R) (a : A), π A (kerIncl (ι A) a) = 1
  π_σ : ∀ (A : CommAlgCat.{max u v} R) (x : X →* Aˣ), π A (σ A x) = x
  ker_cover : ∀ (A : CommAlgCat.{max u v} R) (e : E A), π A e = 1 → ∃ a : A, kerIncl (ι A) a = e
  conj : ∀ (A : CommAlgCat.{max u v} R) (x : X →* Aˣ) (a : A),
    σ A x * kerIncl (ι A) a * (σ A x)⁻¹ = kerIncl (ι A) ((x χ : A) * a)
  ι_comp : ∀ {A B : CommAlgCat.{max u v} R} (f : A →ₐ[R] B) (a : A),
    Emap f (kerIncl (ι A) a) = kerIncl (ι B) (f a)
  σ_comp : ∀ {A B : CommAlgCat.{max u v} R} (f : A →ₐ[R] B) (x : X →* Aˣ),
    Emap f (σ A x) = σ B (mapPt f x)

attribute [instance] CompatibleExtension.grp

namespace CompatibleExtension

variable {χ : X} (P : CompatibleExtension R X χ)

theorem defect_exists (A : CommAlgCat.{max u v} R) (x y : X →* Aˣ) :
    ∃ a : A, kerIncl (P.ι A) a = P.σ A x * P.σ A y * (P.σ A (x * y))⁻¹ :=
  P.ker_cover A _ (by rw [map_mul, map_mul, map_inv, P.π_σ, P.π_σ, P.π_σ, mul_inv_cancel])

/-- The left defect, chosen in each value algebra. -/
noncomputable def defect (A : CommAlgCat.{max u v} R) (x y : X →* Aˣ) : A :=
  Classical.choose (P.defect_exists A x y)

theorem defect_spec (A : CommAlgCat.{max u v} R) (x y : X →* Aˣ) :
    P.σ A x * P.σ A y = kerIncl (P.ι A) (P.defect A x y) * P.σ A (x * y) := by
  rw [defect, Classical.choose_spec (P.defect_exists A x y), inv_mul_cancel_right]

/-- **Defect naturality**, derived from the defining equation and receiver injectivity. -/
theorem defect_naturality {A B : CommAlgCat.{max u v} R} (f : A →ₐ[R] B) (x y : X →* Aˣ) :
    f (P.defect A x y) = P.defect B (mapPt f x) (mapPt f y) := by
  have h := congrArg (P.Emap f) (P.defect_spec A x y)
  rw [map_mul, map_mul, P.σ_comp, P.σ_comp, P.ι_comp, P.σ_comp, mapPt_mul,
    P.defect_spec B] at h
  exact kerIncl_injective (P.ι_injective B) (mul_right_cancel h).symm

/-- The universal pair algebra. -/
noncomputable abbrev univAlg : CommAlgCat.{max u v} R := CommAlgCat.of R (MonoidAlgebra R (X × X))

/-- The same defect at the universal pair. -/
noncomputable def univDefect : MonoidAlgebra R (X × X) :=
  P.defect (univAlg (R := R) (X := X)) (unitPt (univPairFst (R := R) (X := X)))
    (unitPt (univPairSnd (R := R) (X := X)))

/-- The universal pair algebra map to `A` determined by `x y`, viewed from `univAlg`. -/
noncomputable def univEval {A : CommAlgCat.{max u v} R} (x y : X →* Aˣ) :
    (univAlg (R := R) (X := X)) →ₐ[R] A :=
  pairEval (algPt (R := R) x) (algPt (R := R) y)

theorem univEval_apply {A : CommAlgCat.{max u v} R} (x y : X →* Aˣ)
    (z : MonoidAlgebra R (X × X)) :
    univEval (R := R) x y z = pairEval (algPt (R := R) x) (algPt (R := R) y) z := rfl

/-- The universal first point goes to `x`. -/
theorem mapPt_univEval_fst {A : CommAlgCat.{max u v} R} (x y : X →* Aˣ) :
    mapPt (univEval (R := R) x y) (unitPt (univPairFst (R := R) (X := X))) = x := by
  ext g
  rw [coe_mapPt, coe_unitPt]
  change pairEval (algPt (R := R) x) (algPt (R := R) y) (univPairFst (of R X g)) = (x g : A)
  rw [univPairFst, mapDomainAlgHom_apply, of_apply, mapDomain_single, pairEval_single, one_smul]
  change algPt (R := R) x (of R X g) * algPt (R := R) y (of R X 1) = (x g : A)
  rw [algPt_of, algPt_of, map_one, Units.val_one, mul_one]

/-- The universal second point goes to `y`. -/
theorem mapPt_univEval_snd {A : CommAlgCat.{max u v} R} (x y : X →* Aˣ) :
    mapPt (univEval (R := R) x y) (unitPt (univPairSnd (R := R) (X := X))) = y := by
  ext g
  rw [coe_mapPt, coe_unitPt]
  change pairEval (algPt (R := R) x) (algPt (R := R) y) (univPairSnd (of R X g)) = (y g : A)
  rw [univPairSnd, mapDomainAlgHom_apply, of_apply, mapDomain_single, pairEval_single, one_smul]
  change algPt (R := R) x (of R X 1) * algPt (R := R) y (of R X g) = (y g : A)
  rw [algPt_of, algPt_of, map_one, Units.val_one, one_mul]

/-- **Coordinate representation**: the defect is the evaluation of the universal defect. -/
theorem defect_eq_pairEval (A : CommAlgCat.{max u v} R) (x y : X →* Aˣ) :
    P.defect A x y = pairEval (algPt (R := R) x) (algPt (R := R) y) P.univDefect := by
  have h := P.defect_naturality (univEval (R := R) x y) (unitPt (univPairFst (R := R) (X := X)))
    (unitPt (univPairSnd (R := R) (X := X)))
  rw [mapPt_univEval_fst, mapPt_univEval_snd] at h
  exact h.symm

/-- Conjugation in `smul` form for the character action. -/
theorem conj_smul (A : CommAlgCat.{max u v} R) :
    letI := charAction χ A
    ∀ (x : X →* Aˣ) (a : A), P.σ A x * kerIncl (P.ι A) a * (P.σ A x)⁻¹ = kerIncl (P.ι A) (x • a) :=
  fun x a => P.conj A x a

/-- The defect satisfies the cocycle law for the character action. -/
theorem defect_cocycle_char (A : CommAlgCat.{max u v} R) (x y z : X →* Aˣ) :
    (x χ : A) * P.defect A y z - P.defect A (x * y) z + P.defect A x (y * z) -
      P.defect A x y = 0 := by
  let _ := charAction χ A
  exact defect_cocycle (P.ι A) (P.σ A) (P.defect A) (P.ι_injective A) (P.conj_smul A)
    (P.defect_spec A) x y z

/-- **The pointwise two-cocycle theorem premise holds for every algebra point** of `D(X)` in every value algebra of the
universe `max u v` (through the unit-character comparison). -/
theorem univDefect_cocycle (A : Type (max u v)) [CommRing A] [Algebra R A]
    (g₁ g₂ g₃ : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    g₁.ofConv (of R X χ) * pairEval g₂.ofConv g₃.ofConv P.univDefect -
        pairEval (g₁ * g₂).ofConv g₃.ofConv P.univDefect +
        pairEval g₁.ofConv (g₂ * g₃).ofConv P.univDefect -
          pairEval g₁.ofConv g₂.ofConv P.univDefect = 0 := by
  let A' : CommAlgCat.{max u v} R := CommAlgCat.of R A
  obtain ⟨x₁, rfl⟩ : ∃ x : X →* (A' : Type (max u v))ˣ, WithConv.toConv (algPt (R := R) x) = g₁ :=
    ⟨unitPt g₁.ofConv, by rw [algPt_unitPt]⟩
  obtain ⟨x₂, rfl⟩ : ∃ x : X →* (A' : Type (max u v))ˣ, WithConv.toConv (algPt (R := R) x) = g₂ :=
    ⟨unitPt g₂.ofConv, by rw [algPt_unitPt]⟩
  obtain ⟨x₃, rfl⟩ : ∃ x : X →* (A' : Type (max u v))ˣ, WithConv.toConv (algPt (R := R) x) = g₃ :=
    ⟨unitPt g₃.ofConv, by rw [algPt_unitPt]⟩
  rw [← algPt_mul, ← algPt_mul]
  rw [algPt_of, ← P.defect_eq_pairEval A', ← P.defect_eq_pairEval A', ← P.defect_eq_pairEval A',
    ← P.defect_eq_pairEval A']
  exact P.defect_cocycle_char A' x₁ x₂ x₃

/-- The same primitive `q = twoCocycleSection F` of the universal defect. -/
noncomputable def univPrimitive : MonoidAlgebra R X := twoCocycleSection P.univDefect

/-- **Coboundary form of the defect** with the same `q`, in every value algebra. -/
theorem defect_eq_coboundary (A : CommAlgCat.{max u v} R) (x y : X →* Aˣ) :
    P.defect A x y = (x χ : A) * algPt (R := R) y P.univPrimitive -
      algPt (R := R) (x * y) P.univPrimitive + algPt (R := R) x P.univPrimitive := by
  rw [P.defect_eq_pairEval A x y]
  have h := pairEval_eq_coboundary_of_points χ P.univDefect P.univDefect_cocycle A
    (WithConv.toConv (algPt (R := R) x)) (WithConv.toConv (algPt (R := R) y))
  rw [h, ← algPt_mul, algPt_of]
  rfl

/-- The compatible family of corrected sections `x ↦ ι(-x(q)) σ x`. -/
noncomputable def naturalSection (A : CommAlgCat.{max u v} R) : (X →* Aˣ) →* P.E A :=
  letI := charAction χ A
  correctedSection (P.ι A) (P.σ A) (P.defect A) (P.conj_smul A) (P.defect_spec A)
    (fun x => algPt (R := R) x P.univPrimitive)
    (fun x y => by rw [P.defect_eq_coboundary A x y]; rfl)

theorem naturalSection_apply (A : CommAlgCat.{max u v} R) (x : X →* Aˣ) :
    P.naturalSection A x = kerIncl (P.ι A) (-algPt (R := R) x P.univPrimitive) * P.σ A x := rfl

/-- **The corrected family consists of sections of `π`.** -/
theorem π_naturalSection (A : CommAlgCat.{max u v} R) (x : X →* Aˣ) :
    P.π A (P.naturalSection A x) = x := by
  rw [naturalSection_apply, map_mul, P.π_ι, P.π_σ]
  ext g
  simp

/-- **Compatibility of the corrected family with all algebra maps.** -/
theorem naturalSection_comp {A B : CommAlgCat.{max u v} R} (f : A →ₐ[R] B) (x : X →* Aˣ) :
    P.Emap f (P.naturalSection A x) = P.naturalSection B (mapPt f x) := by
  rw [naturalSection_apply, naturalSection_apply, map_mul, P.ι_comp, P.σ_comp, map_neg,
    algPt_mapPt, AlgHom.comp_apply]

end CompatibleExtension

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
