import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StageKernelCoordinate
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.TwistedDefectDescent

/-! # The stage kernel coordinate as a morphism, and the stage defect (background for Milne 17.61)

The `Ga` group is the same
`AdditiveGroupScheme.groupObject k` used by both.

* `kernel_isAffine`: for affine `E`, `H` and the whole kernel square
 `IsPullback n (toUnit N) p η[H]`, the kernel `N` is affine (Scheme base change of the affine
 morphism `η`). No affineness premise on `N` is needed below.
* `gaVal_pt`: for `s : Γ(Y)`, the `Ga` point `g ≫ TwistedDefect.pt Y s` of an affine point
 `g : affine T ⟶ Y` has value `coordinates Γ(Y) (g ≫ globalIso Y) s`.
* `translation_law`: stage kernel coordinate's law for `s` on all affine `k`-algebra points gives, for the morphism
 `pt Y s : Y ⟶ Ga`, the law `(e * (a ≫ i)) ≫ pt Y s = (e ≫ pt Y s) * (a ≫ j)` on every scheme
 test `X` (this is `hs`). The proof reads the universal point of `Y ⊗ N` through its Γ-Spec iso; nothing is chosen on `X`.
* `exists_stage_translation`: for pullback extension's stage `object q s` (`q` flat and surjective) there is a
 stage kernel coordinate stage coordinate `c₀ : Γ(object q s)` (stage kernel coordinate's law on all affine points) such that
 `σ = pt c₀ : object q s ⟶ Ga` has that law for the same `ns q s n hk` and `j`.
* `exists_stage_defect`: with a regular function `w` on `affine R`, twisted defect descent's conjugation law `hconj`
 for `ps`/`ns`, and multiplicativity `hw`, there are the same `c₀` and `σ = pt c₀` with both laws
 and `c` on `affine R ⊗ affine R` with `(ps ⊗ₘ ps) ≫ c = TwistedDefect.map ps σ w` and twisted defect descent's
 right 2-cocycle law on every scheme test. `σ` is a regular map, not a homomorphism or splitting. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageDefect

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaStageDefect {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Affine

variable {k : Type u} [CommRing k]
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [MonObj H] [IsAffine E.left] [IsAffine H.left]
  (p : E ⟶ H) (n : N ⟶ E) (hk : IsPullback n (toUnit N) p η[H])

include hk in
/-- **The whole kernel of a map of affine groups is affine.** -/
theorem kernel_isAffine : IsAffine N.left := by
  have hP : IsPullback (toUnit N).left n.left (η[H] : 𝟙_ _ ⟶ H).left p.left :=
    (hk.map (Over.forget _)).flip
  have : IsAffine (𝟙_ (Over (NaiveOrthogonal.Base (A := k)))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  have : IsAffineHom (η[H] : 𝟙_ _ ⟶ H).left := isAffineHom_of_isAffine _
  have : IsAffineHom n.left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hP inferInstance
  exact isAffine_of_isAffineHom n.left

end Affine

section Bridge

variable {k : Type u} [CommRing k] {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left]

/-- The value of the `Ga` point of `s : Γ(Y)` at an affine point is the coordinate of `s`. -/
theorem gaVal_pt (s : NaiveOrthogonal.globalRing Y) {T : Type u} [CommRing T] [Algebra k T]
    (g : affine (A := k) T ⟶ Y) :
    OverGaExtension.gaVal (g ≫ TwistedDefect.pt Y s) =
      coordinates (NaiveOrthogonal.globalRing Y) (g ≫ (ComponentAffine.globalIso Y).hom) s := by
  apply OverGaExtension.globalUnit_injective (k := k)
  rw [← OverGaExtension.schemePoints_eq]
  change TwistedDefect.val (g ≫ TwistedDefect.pt Y s) = _
  have h := congrArg (fun φ => φ s)
    (OverGaExtension.affineOverHomEquiv_eq (k := k) (g ≫ (ComponentAffine.globalIso Y).hom))
  simp only [AlgHom.comp_apply] at h
  rw [TwistedDefect.val_comp, TwistedDefect.val_pt, ← h, NaiveOrthogonal.affineOverHomEquiv_comp,
    AffineRegularFunctionDescent.globalIso_coordinates, AlgHom.comp_id]

end Bridge

section Generic

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left] [GrpObj Y]
  (f : Y ⟶ affine (A := k) R) [IsMonHom f]
  {N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N]
  (i : N ⟶ Y) [IsMonHom i] (hk : IsPullback i (toUnit N) f η[affine (A := k) R])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]

omit [GrpObj N] [IsMonHom f] [IsMonHom i] [IsMonHom j] in
include hk in
/-- **stage kernel coordinate's affine-point law gives `hs` on every scheme test** for `pt Y s`. -/
theorem translation_law (s : NaiveOrthogonal.globalRing Y)
    (hs : ∀ (T : Type u) [CommRing T] [Algebra k T] (e : affine (A := k) T ⟶ Y)
      (x : affine (A := k) T ⟶ N),
      coordinates (NaiveOrthogonal.globalRing Y)
          ((e * (x ≫ i)) ≫ (ComponentAffine.globalIso Y).hom) s =
        coordinates (NaiveOrthogonal.globalRing Y) (e ≫ (ComponentAffine.globalIso Y).hom) s +
          OverGaExtension.gaVal (x ≫ j))
    (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ Y) (a : X ⟶ N) :
    (e * (a ≫ i)) ≫ TwistedDefect.pt Y s = (e ≫ TwistedDefect.pt Y s) * (a ≫ j) := by
  have : IsAffine (affine (A := k) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have : IsAffine N.left := kernel_isAffine f i hk
  have : IsAffine (Y ⊗ N).left := AffineKernelCharacterDefectDescent.product_affine Y N
  have key : ∀ (T : Type u) [CommRing T] [Algebra k T] (e : affine (A := k) T ⟶ Y)
      (x : affine (A := k) T ⟶ N),
      (e * (x ≫ i)) ≫ TwistedDefect.pt Y s = (e ≫ TwistedDefect.pt Y s) * (x ≫ j) := by
    intro T _ _ e x
    have hinj : ∀ q r : affine (A := k) T ⟶ AdditiveGroupScheme.object k,
        OverGaExtension.gaVal q = OverGaExtension.gaVal r → q = r := fun q r h => by
      rw [← OverGaExtension.gaPt_gaVal q, h, OverGaExtension.gaPt_gaVal]
    apply hinj
    rw [OverGaExtension.gaVal_mul, gaVal_pt, gaVal_pt]
    exact hs T e x
  let φ := (ComponentAffine.globalIso (Y ⊗ N)).inv
  have hA : φ ≫ (fst Y N * (snd Y N ≫ i)) = (φ ≫ fst Y N) * ((φ ≫ snd Y N) ≫ i) := by
    rw [MonObj.comp_mul, Category.assoc]
  have hB : φ ≫ ((fst Y N ≫ TwistedDefect.pt Y s) * (snd Y N ≫ j)) =
      ((φ ≫ fst Y N) ≫ TwistedDefect.pt Y s) * ((φ ≫ snd Y N) ≫ j) := by
    rw [MonObj.comp_mul, Category.assoc, Category.assoc]
  have hU : (fst Y N * (snd Y N ≫ i)) ≫ TwistedDefect.pt Y s =
      (fst Y N ≫ TwistedDefect.pt Y s) * (snd Y N ≫ j) := by
    rw [← cancel_epi φ, ← Category.assoc, hA, hB]
    exact key _ _ _
  have hL : (e * (a ≫ i)) ≫ TwistedDefect.pt Y s =
      lift e a ≫ ((fst Y N * (snd Y N ≫ i)) ≫ TwistedDefect.pt Y s) := by
    rw [← Category.assoc, MonObj.comp_mul, lift_fst, ← Category.assoc, lift_snd]
  have hR : (e ≫ TwistedDefect.pt Y s) * (a ≫ j) =
      lift e a ≫ ((fst Y N ≫ TwistedDefect.pt Y s) * (snd Y N ≫ j)) := by
    rw [MonObj.comp_mul, ← Category.assoc, lift_fst, ← Category.assoc, lift_snd]
  rw [hL, hR, hU]

end Generic

section Stage

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [GrpObj (affine (A := k) R)] [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q] (s : affine (A := k) R ⟶ H) [IsMonHom s] [Mono s]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsMonHom j]

/-- The group structure of the pulled-back extension (`ClosedGroupPreimage`). -/
local instance objectGroupStageDefect : GrpObj (SectionPullback.object q s) :=
  ClosedGroupPreimage.groupObject q s

/-- **`hs` for a stage**: the same stage kernel coordinate stage coordinate `c₀` (with stage kernel coordinate's law on
all affine points) gives `σ = pt c₀` with `σ(e · ns(a)) = σ(e) + j(a)` on every scheme test. -/
theorem exists_stage_translation [Flat q.left] [Surjective q.left] :
    haveI := SectionPullback.object_isAffine R q s
    ∃ c₀ : NaiveOrthogonal.globalRing (SectionPullback.object q s),
      (∀ (T : Type u) [CommRing T] [Algebra k T]
        (e : affine (A := k) T ⟶ SectionPullback.object q s) (x : affine (A := k) T ⟶ N),
        coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
            ((e * (x ≫ SectionPullback.ns q s n hk)) ≫
              (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ =
          coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
              (e ≫ (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ +
            OverGaExtension.gaVal (x ≫ j)) ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ SectionPullback.object q s)
        (a : X ⟶ N),
        (e * (a ≫ SectionPullback.ns q s n hk)) ≫ TwistedDefect.pt _ c₀ =
          (e ≫ TwistedDefect.pt _ c₀) * (a ≫ j) := by
  have := SectionPullback.object_isAffine R q s
  have := SectionPullback.ps_isMonHom q s
  have := SectionPullback.ns_isMonHom q s n hk
  obtain ⟨c₀, hc₀⟩ := StageKernel.exists_stage_coordinate R q s n hk j
  exact ⟨c₀, hc₀, translation_law R (SectionPullback.ps q s)
    (SectionPullback.ns q s n hk) (SectionPullback.ns_isPullback q s n hk) j c₀ hc₀⟩

/-- **The twisted defect of a stage descends, with its right 2-cocycle law**, for the
same `σ = pt c₀` of the stage kernel coordinate stage coordinate `c₀` and the same descended `c`. -/
theorem exists_stage_defect [Flat q.left] [Surjective q.left]
    (w : affine (A := k) R ⟶ AdditiveGroupScheme.object k)
    (hconj : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ SectionPullback.object q s)
      (a b : X ⟶ N),
      b ≫ SectionPullback.ns q s n hk = e⁻¹ * ((a ≫ SectionPullback.ns q s n hk) * e) →
        TwistedDefect.val (b ≫ j) =
          TwistedDefect.val (e ≫ SectionPullback.ps q s ≫ w) * TwistedDefect.val (a ≫ j))
    (hw : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h h' : X ⟶ affine (A := k) R),
      TwistedDefect.val ((h * h') ≫ w) = TwistedDefect.val (h ≫ w) * TwistedDefect.val (h' ≫ w)) :
    haveI := SectionPullback.object_isAffine R q s
    ∃ c₀ : NaiveOrthogonal.globalRing (SectionPullback.object q s),
      (∀ (T : Type u) [CommRing T] [Algebra k T]
        (e : affine (A := k) T ⟶ SectionPullback.object q s) (x : affine (A := k) T ⟶ N),
        coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
            ((e * (x ≫ SectionPullback.ns q s n hk)) ≫
              (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ =
          coordinates (NaiveOrthogonal.globalRing (SectionPullback.object q s))
              (e ≫ (ComponentAffine.globalIso (SectionPullback.object q s)).hom) c₀ +
            OverGaExtension.gaVal (x ≫ j)) ∧
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (e : X ⟶ SectionPullback.object q s)
        (a : X ⟶ N),
        (e * (a ≫ SectionPullback.ns q s n hk)) ≫ TwistedDefect.pt _ c₀ =
          (e ≫ TwistedDefect.pt _ c₀) * (a ≫ j)) ∧
      ∃ c : affine (A := k) R ⊗ affine (A := k) R ⟶ AdditiveGroupScheme.object k,
        (SectionPullback.ps q s ⊗ₘ SectionPullback.ps q s) ≫ c =
            TwistedDefect.map (SectionPullback.ps q s) (TwistedDefect.pt _ c₀) w ∧
          ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (h₁ h₂ h₃ : X ⟶ affine (A := k) R),
            TwistedDefect.val (h₃ ≫ w) * TwistedDefect.val (lift h₁ h₂ ≫ c) -
                TwistedDefect.val (lift h₁ (h₂ * h₃) ≫ c) +
                TwistedDefect.val (lift (h₁ * h₂) h₃ ≫ c) -
                TwistedDefect.val (lift h₂ h₃ ≫ c) = 0 := by
  have := SectionPullback.object_isAffine R q s
  have : IsAffine (affine (A := k) R).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have := SectionPullback.ps_isMonHom q s
  have := SectionPullback.ns_isMonHom q s n hk
  obtain ⟨c₀, hc₀, hσ⟩ := exists_stage_translation R q s n hk j
  obtain ⟨c, hc⟩ := TwistedDefect.exists_defect (SectionPullback.ps q s)
    (SectionPullback.ns q s n hk) (SectionPullback.ns_isPullback q s n hk) j
    (TwistedDefect.pt _ c₀) w hσ hconj (SectionPullback.ps_flat q s)
    (SectionPullback.ps_surjective q s)
  exact ⟨c₀, hc₀, hσ, c, hc, fun X h₁ h₂ h₃ => TwistedDefect.cocycle (SectionPullback.ps q s)
    (TwistedDefect.pt _ c₀) w c hc hw (SectionPullback.ps_flat q s)
    (SectionPullback.ps_surjective q s) h₁ h₂ h₃⟩

end Stage

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StageDefect
