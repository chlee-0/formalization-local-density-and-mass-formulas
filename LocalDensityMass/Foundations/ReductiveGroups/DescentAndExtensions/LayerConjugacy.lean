import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StableSubgroupCrossedHom
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedCoordinateSurjectivity
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalDefectCoboundary
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.StageDefectDescent

/-! # Two torus sections over one layer are conjugate (background for Milne 17.61)

Setting: general kernel layer lift's generic layer: a group map `q : E ⟶ H` of affine groups, the whole kernel square
`hk : IsPullback n (toUnit _) q η`, a closed immersion group map `j : N ⟶ Ga`, a weight
`w : H ⟶ Ga` and the inverse-right conjugation law `hconj` (triangular layer conjugation/general kernel layer lift shape). `D(X) = affine k[X]` with
its GIVEN group and `hΔ`, `X` torsion free.

* `exists_conj`: for every `χ` and every pair of group maps `s₁ s₂ : D(X) ⟶ E` with `s₁ ≫ q = s₂ ≫ q`
 and `(s₁ ≫ q) ≫ w = character χ`, there is a `k`-point `a : 𝟙_ ⟶ N` with
 `s₂ = u⁻¹ * (s₁ * u)`, `u = toUnit _ ≫ a ≫ n` (Milne 16.27, one layer).

Proof. `δ = s₁⁻¹ * s₂` lies over `1`, so `δ = d ≫ n` (`hk`). On affine points `x y` of `D(X)`,
`(x * y) ≫ d = b * (y ≫ d)` with `b ≫ n = (y ≫ s₁)⁻¹ * ((x ≫ d ≫ n) * (y ≫ s₁))`, so `hconj` gives
`f(xy) = χ(y) f(x) + f(y)` for `f = gaVal (d ≫ j) ∈ k[X]`; commutativity of `D(X)` (`conv_comm`) gives
crossed homomorphism theorem's law and `f = c • (of χ - 1)`. The point: with `φ` the coordinate map of `j` (through the
Γ-Spec iso of the affine `N`), every `P ∈ ker φ` has `P(f) = 0`. If `χ = 1`, `f = 0` and `c := 0`;
otherwise `of χ` is transcendental (`χ` of infinite order), so `P(-c) = 0`. As `φ` is surjective (`j`
closed), evaluation at `-c` factors through `φ`, giving `a` with `j(a) = -c`. Finally `d` equals the
map with coordinate `-c (1 - χ) = f` (by `hconj` again), by `Mono j`.

No characteristic premise, no `Mono`/flatness premise on `s₁`, `s₂`, `q`; no uniqueness of `a`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerConjugacy

universe u

attribute [local instance] Over.cartesianMonoidalCategory

local instance ownGaLayerConjugacy {k : Type u} [CommRing k] :
    GrpObj (AdditiveGroupScheme.object k) :=
  AdditiveGroupScheme.groupObject k

section Scalars

variable {k : Type u} [CommRing k]

/-- The scalar value of an inverse `Ga` point. -/
theorem gaVal_inv {T : Type u} [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    OverGaExtension.gaVal p⁻¹ = -OverGaExtension.gaVal p := by
  have h := OverGaExtension.gaVal_mul (k := k) p⁻¹ p
  rw [inv_mul_cancel, ← OverGaExtension.gaPt_zero (k := k) (T := T),
    OverGaExtension.gaVal_gaPt] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- On an affine test, `TwistedDefect.val` and `gaVal` determine each other. -/
theorem val_eq_iff {T : Type u} [CommRing T] [Algebra k T]
    (p q r : affine (A := k) T ⟶ AdditiveGroupScheme.object k) :
    TwistedDefect.val p = TwistedDefect.val q * TwistedDefect.val r ↔
      OverGaExtension.gaVal p = OverGaExtension.gaVal q * OverGaExtension.gaVal r := by
  rw [DiagonalDefect.val_affine, DiagonalDefect.val_affine, DiagonalDefect.val_affine, ← map_mul]
  exact (OverGaExtension.globalUnit_injective (k := k)).eq_iff

/-- A `Ga` point through `affine k` is constant: its value is the image of a scalar. -/
theorem gaVal_const {T : Type u} [CommRing T] [Algebra k T] (t : affine (A := k) T ⟶ affine (A := k) k)
    (F : affine (A := k) k ⟶ AdditiveGroupScheme.object k) :
    OverGaExtension.gaVal (t ≫ F) = algebraMap k T (OverGaExtension.gaVal F) := by
  rw [← affineMap_coordinates k t, KernelDifference.gaVal_comp]
  exact (coordinates k t).commutes _

/-- **Transcendence.** If `n ↦ χ ^ n` is injective, `Polynomial.aeval (of χ)` is injective. -/
theorem aeval_of_injective {X : Type u} [CommMonoid X] {χ : X}
    (hχ : Function.Injective fun n : ℕ => χ ^ n) :
    Function.Injective (Polynomial.aeval (R := k) (MonoidAlgebra.of k X χ)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  ext m
  have hc := congrArg (fun F : MonoidAlgebra k X => F.coeff (χ ^ m)) hQ
  simp only [Polynomial.aeval_eq_sum_range, MonoidAlgebra.of_apply, MonoidAlgebra.single_pow,
    one_pow] at hc
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
  simp_rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hc
  by_cases hm : m < Q.natDegree + 1
  · rw [Finset.sum_eq_single m] at hc
    · simpa using hc
    · intro b _ hb
      simp [show χ ^ b ≠ χ ^ m from fun h => hb (hχ h)]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

end Scalars

variable {X : Type u} [CommGroup X] [IsMulTorsionFree X]

/-- `Monoid X` comes from the commutative character group. -/
local instance (priority := 10000) monoidOfCommGroupLayerConjugacy : Monoid X :=
  CommMonoid.toMonoid

section Conjugacy

variable {k : Type u} [Field k] [IsAlgClosed k]
  [GrpObj (affine (A := k) (MonoidAlgebra k X))]
  (hΔ : comultiplication (A := k) (MonoidAlgebra k X) =
    Bialgebra.comulAlgHom k (MonoidAlgebra k X))
  (χ : X)
  {E H N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H] [GrpObj N]
  [IsAffine E.left] [IsAffine H.left]
  (q : E ⟶ H) [IsMonHom q]
  (n : N ⟶ E) [IsMonHom n] (hk : IsPullback n (toUnit _) q η[H])
  (j : N ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion j.left] [IsMonHom j]
  (w : H ⟶ AdditiveGroupScheme.object k)
  (hconj : ∀ (Y : Over (NaiveOrthogonal.Base (A := k))) (e : Y ⟶ E) (a b : Y ⟶ N),
    b ≫ n = e⁻¹ * ((a ≫ n) * e) →
      TwistedDefect.val (b ≫ j) = TwistedDefect.val (e ≫ q ≫ w) * TwistedDefect.val (a ≫ j))

include hk in
/-- Every point of `E` over `1` lies in `N`. -/
theorem kernel_lift {Y : Over (NaiveOrthogonal.Base (A := k))} (x : Y ⟶ E) (hx : x ≫ q = 1) :
    ∃ b : Y ⟶ N, b ≫ n = x :=
  ⟨hk.lift x (toUnit Y) (by rw [hx, Hom.one_def]), hk.lift_fst _ _ _⟩

include hk in
/-- Points of `N` are determined by their image in `E`. -/
theorem kernel_ext {Y : Over (NaiveOrthogonal.Base (A := k))} (b b' : Y ⟶ N)
    (h : b ≫ n = b' ≫ n) : b = b' :=
  hk.hom_ext h (toUnit_unique _ _)

include hk in
theorem n_comp_q : n ≫ q = 1 := hk.w.trans Hom.one_def.symm

include hk hconj in
/-- **The crossed law** of the difference `d` on affine points: `f(xy) = χ(y) f(x) + f(y)`. -/
theorem crossed_affine (s₁ s₂ : affine (A := k) (MonoidAlgebra k X) ⟶ E) [IsMonHom s₁] [IsMonHom s₂]
    (d : affine (A := k) (MonoidAlgebra k X) ⟶ N) (hd : d ≫ n = s₁⁻¹ * s₂)
    {A : Type u} [CommRing A] [Algebra k A]
    (x y : affine (A := k) A ⟶ affine (A := k) (MonoidAlgebra k X)) :
    OverGaExtension.gaVal ((x * y) ≫ d ≫ j) =
      OverGaExtension.gaVal (y ≫ s₁ ≫ q ≫ w) * OverGaExtension.gaVal (x ≫ d ≫ j) +
        OverGaExtension.gaVal (y ≫ d ≫ j) := by
  have hnq := n_comp_q q n hk
  let e := y ≫ s₁
  have hz : (e⁻¹ * ((x ≫ d ≫ n) * e)) ≫ q = 1 := by
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hnq, MonObj.comp_one, one_mul,
      inv_mul_cancel]
  obtain ⟨b, hb⟩ := kernel_lift q n hk _ hz
  have hc := hconj _ e (x ≫ d) b (by rw [hb, Category.assoc])
  rw [val_eq_iff] at hc
  have hxy : (x * y) ≫ d = b * (y ≫ d) := by
    apply kernel_ext q n hk
    simp only [Category.assoc, hd, MonObj.mul_comp, hb, MonObj.comp_mul, GrpObj.comp_inv, e]
    group
  rw [← Category.assoc, hxy, MonObj.mul_comp, OverGaExtension.gaVal_mul, hc]
  simp only [Category.assoc, e]

include hΔ hk hconj in
/-- **Hopf form** of the crossed law, with crossed homomorphism theorem's orientation (commutativity of `D(X)`). -/
theorem crossed_hopf (s₁ s₂ : affine (A := k) (MonoidAlgebra k X) ⟶ E) [IsMonHom s₁] [IsMonHom s₂]
    (hw : (s₁ ≫ q) ≫ w = DiagonalDefect.character χ)
    (d : affine (A := k) (MonoidAlgebra k X) ⟶ N) (hd : d ≫ n = s₁⁻¹ * s₂)
    (A : Type u) [CommRing A] [Algebra k A] (g g' : WithConv (MonoidAlgebra k X →ₐ[k] A)) :
    (g * g').ofConv (OverGaExtension.gaVal (d ≫ j)) =
      g.ofConv (OverGaExtension.gaVal (d ≫ j)) +
        g.ofConv (MonoidAlgebra.of k X χ) * g'.ofConv (OverGaExtension.gaVal (d ≫ j)) := by
  have hval : ∀ φ : MonoidAlgebra k X →ₐ[k] A,
      φ (OverGaExtension.gaVal (d ≫ j)) = OverGaExtension.gaVal (affineMap φ ≫ d ≫ j) :=
    fun φ => (KernelDifference.gaVal_comp φ (d ≫ j)).symm
  have hlaw := crossed_affine q n hk j w hconj s₁ s₂ d hd (affineMap g'.ofConv) (affineMap g.ofConv)
  rw [DiagonalDefect.mul_affineMap hΔ g' g, ← DiagonalDefect.conv_comm g g'] at hlaw
  have hwg : affineMap g.ofConv ≫ s₁ ≫ q ≫ w = affineMap g.ofConv ≫ DiagonalDefect.character χ := by
    rw [← hw]
    simp only [Category.assoc]
  rw [hwg, DiagonalDefect.gaVal_character] at hlaw
  rw [hval, hval, hval, hlaw]
  ring

/-- The coordinate map of `j` through the Γ-Spec iso of an affine `N`. -/
def coordinateMap [IsAffine N.left] :
    AdditiveGroupScheme.Ring k →ₐ[k] NaiveOrthogonal.globalRing N :=
  coordinates (AdditiveGroupScheme.Ring k) ((ComponentAffine.globalIso N).inv ≫ j)

/-- Every function vanishing on `N` vanishes at the value of every point of `N`. -/
theorem aeval_val_eq_zero [IsAffine N.left] {T : Type u} [CommRing T] [Algebra k T]
    (b : affine (A := k) T ⟶ N) (P : AdditiveGroupScheme.Ring k)
    (hP : P ∈ RingHom.ker (coordinateMap j)) :
    MvPolynomial.aeval (fun _ => OverGaExtension.gaVal (b ≫ j)) P = 0 := by
  have hb : b ≫ j = affineMap (coordinates _ (b ≫ (ComponentAffine.globalIso N).hom)) ≫
      ((ComponentAffine.globalIso N).inv ≫ j) := by
    rw [affineMap_coordinates, Category.assoc, Iso.hom_inv_id_assoc]
  have hcoord : coordinates (AdditiveGroupScheme.Ring k) (b ≫ j) =
      MvPolynomial.aeval (fun _ => OverGaExtension.gaVal (b ≫ j)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [← hcoord, hb, coordinates_comp]
  change coordinates _ (b ≫ (ComponentAffine.globalIso N).hom) (coordinateMap j P) = 0
  rw [RingHom.mem_ker.mp hP, map_zero]

include hΔ hk hconj in
/-- **One layer (Milne 16.27).** Two group maps `D(X) ⟶ E` over the same map to `H` are conjugate by
a `k`-point of the kernel `N`. -/
theorem exists_conj (s₁ s₂ : affine (A := k) (MonoidAlgebra k X) ⟶ E) [IsMonHom s₁] [IsMonHom s₂]
    (hq : s₁ ≫ q = s₂ ≫ q) (hw : (s₁ ≫ q) ≫ w = DiagonalDefect.character χ) :
    ∃ a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ N,
      s₂ = (toUnit _ ≫ a ≫ n)⁻¹ * (s₁ * (toUnit _ ≫ a ≫ n)) := by
  have hnq := n_comp_q q n hk
  have : IsAffine N.left := StageDefect.kernel_isAffine q n hk
  have : Mono j := Over.mono_of_mono_left _
  -- The difference over `1`.
  have hδ : (s₁⁻¹ * s₂) ≫ q = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hq, inv_mul_cancel]
  obtain ⟨d, hd⟩ := kernel_lift q n hk _ hδ
  set f := OverGaExtension.gaVal (d ≫ j) with hf_def
  -- crossed homomorphism theorem: `f = c₀ • (of χ - 1)`.
  obtain ⟨c₀, hc₀⟩ := (crossedHom_iff χ f).mp (crossed_hopf hΔ χ q n hk j w hconj s₁ s₂ hw d hd)
  -- The closed coordinate map and the principal scalar `c` with `P(-c) = 0` on `ker φ`.
  have hsurj : Function.Surjective (coordinateMap j) := by
    have : IsClosedImmersion ((ComponentAffine.globalIso N).inv ≫ j).left := by
      change IsClosedImmersion ((ComponentAffine.globalIso N).inv.left ≫ j.left)
      infer_instance
    exact FiniteFunctionGroup.closed_coordinates_surjective _
  obtain ⟨c, hfc, hvan⟩ : ∃ c : k, f = c • (MonoidAlgebra.of k X χ - 1) ∧
      ∀ P ∈ RingHom.ker (coordinateMap j), MvPolynomial.aeval (fun _ => -c) P = 0 := by
    rcases eq_one_or_injective_pow χ with rfl | hinj
    · refine ⟨0, by rw [hc₀, map_one, sub_self, smul_zero, smul_zero], fun P hP => ?_⟩
      have h0 := aeval_val_eq_zero j (1 : affine (A := k) k ⟶ N) P hP
      rw [MonObj.one_comp, ← OverGaExtension.gaPt_zero (k := k) (T := k),
        OverGaExtension.gaVal_gaPt] at h0
      rwa [neg_zero]
    · refine ⟨c₀, hc₀, fun P hP => ?_⟩
      have hd0 := aeval_val_eq_zero j d P hP
      rw [← hf_def, hc₀] at hd0
      let ev := Polynomial.aeval (R := k) (MonoidAlgebra.of k X χ)
      let Q := MvPolynomial.aeval (fun _ => Polynomial.C c₀ * (Polynomial.X - 1)) P
      have hQ : ev Q = 0 := by
        rw [MvPolynomial.comp_aeval_apply]
        convert hd0 using 2
        funext
        simp [ev, Algebra.smul_def]
      have hQ0 : Q = 0 := (aeval_of_injective hinj) (hQ.trans (map_zero ev).symm)
      have h := congrArg (Polynomial.aeval (R := k) (0 : k)) hQ0
      rw [MvPolynomial.comp_aeval_apply, map_zero] at h
      convert h using 2
      funext
      simp
  -- The `k`-point `a` of `N` with `j(a) = -c`.
  let ψ : NaiveOrthogonal.globalRing N →ₐ[k] k :=
    (Ideal.Quotient.liftₐ (RingHom.ker (coordinateMap j)) (MvPolynomial.aeval fun _ => -c)
      hvan).comp (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
  have hψ : ψ.comp (coordinateMap j) = MvPolynomial.aeval fun _ => -c := by
    apply AlgHom.ext
    intro P
    simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [show (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (coordinateMap j P) =
        Ideal.Quotient.mk _ P from
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm_apply_apply (Ideal.Quotient.mk _ P)]
    rfl
  let a₀ : affine (A := k) k ⟶ N := affineMap ψ ≫ (ComponentAffine.globalIso N).inv
  have ha₀ : OverGaExtension.gaVal (a₀ ≫ j) = -c := by
    change OverGaExtension.gaVal (affineMap ψ ≫ ((ComponentAffine.globalIso N).inv ≫ j)) = -c
    rw [KernelDifference.gaVal_comp]
    change ψ (coordinateMap j (AdditiveGroupScheme.coordinate k)) = -c
    rw [← AlgHom.comp_apply, hψ, AdditiveGroupScheme.coordinate, MvPolynomial.aeval_X]
  let a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ N :=
    (ConnectedOpenGroupImage.baseIso (k := k)).inv ≫ a₀
  refine ⟨a, ?_⟩
  -- The constant point `a' = toUnit ≫ a` on `D(X)` has value `-c`.
  let a' : affine (A := k) (MonoidAlgebra k X) ⟶ N := toUnit _ ≫ a
  have ha' : OverGaExtension.gaVal (a' ≫ j) = algebraMap k (MonoidAlgebra k X) (-c) := by
    have h := gaVal_const (toUnit (affine (A := k) (MonoidAlgebra k X)) ≫
      (ConnectedOpenGroupImage.baseIso (k := k)).inv) (a₀ ≫ j)
    rw [ha₀] at h
    rw [← h]
    simp only [a', a, Category.assoc]
  -- The principal map `P = b'' * a'` with `P ≫ n = (s₁⁻¹ * (u⁻¹ * s₁)) * u`.
  set u := toUnit _ ≫ a ≫ n with hu_def
  have hun : a' ≫ n = u := by rw [hu_def, Category.assoc]
  have hz : (s₁⁻¹ * ((a'⁻¹ ≫ n) * s₁)) ≫ q = 1 := by
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hnq, MonObj.comp_one, inv_one,
      one_mul, inv_mul_cancel]
  obtain ⟨b, hb⟩ := kernel_lift q n hk _ hz
  have hcb := hconj _ s₁ a'⁻¹ b hb
  rw [val_eq_iff] at hcb
  have hdP : d = b * a' := by
    apply (cancel_mono j).mp
    rw [← OverGaExtension.gaPt_gaVal (d ≫ j), ← OverGaExtension.gaPt_gaVal ((b * a') ≫ j)]
    congr 1
    rw [MonObj.mul_comp, OverGaExtension.gaVal_mul, hcb, GrpObj.inv_comp, gaVal_inv, ha',
      ← hf_def, hfc]
    have hw' : OverGaExtension.gaVal (s₁ ≫ q ≫ w) = MonoidAlgebra.of k X χ := by
      rw [← Category.assoc, hw, DiagonalDefect.character, OverGaExtension.gaVal_gaPt]
    rw [hw', Algebra.smul_def, map_neg]
    ring
  have hfinal : s₁⁻¹ * s₂ = s₁⁻¹ * ((u⁻¹ * s₁) * u) := by
    rw [← hd, hdP, MonObj.mul_comp, hb, hun, GrpObj.inv_comp, hun]
    group
  have h2 := mul_left_cancel hfinal
  rw [h2]
  group

end Conjugacy

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LayerConjugacy
