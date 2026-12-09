import LocalDensityMass.Foundations.LocalFields.AdicParameterComparison

/-! A point-preserving lift respects every finite adic filtration and extends
canonically to completions. No inverse or completion-kernel certificate is used. -/
noncomputable section
namespace LocalDensityMass.LiftedAdicComparison
universe u
variable {A P E : Type u} [CommRing A] [CommRing P] [CommRing E]
  [Algebra A P] [Algebra A E]
variable (J : Ideal P)

/-- Every positive projection retains the augmentation projection. -/
theorem factor_evalOne {m : ℕ} (hm : m ≠ 0) (x : AdicCompletion J P) :
    Ideal.Quotient.factor (Ideal.pow_le_self hm) (AdicCompletion.evalₐ J m x) =
      AdicCompletion.evalOneₐ J x := by
  induction x using AdicCompletion.induction_on with
  | h f =>
    rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
      AdicCompletion.evalOneₐ, AlgHom.comp_apply, AdicCompletion.evalₐ_mk]
    change Ideal.Quotient.mk J (f.val m) = Ideal.Quotient.mk J (f.val 1)
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa [Ideal.smul_top_eq_map] using
      SModEq.sub_mem.mp (f.property (Nat.one_le_iff_ne_zero.mpr hm)).symm

/-- Zero first projection gives ideal membership at every finite projection. -/
theorem eval_mem_map_of_evalOne_zero (m : ℕ) (x : AdicCompletion J P)
    (hx : AdicCompletion.evalOneₐ J x = 0) :
    AdicCompletion.evalₐ J m x ∈ J.map (Ideal.Quotient.mk (J ^ m)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)
  by_cases hm : m = 0
  · subst m
    have hz : Ideal.Quotient.mk (J ^ 0) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)
    rw [← hp, hz]
    exact Ideal.zero_mem _
  · have h := factor_evalOne J hm x
    rw [← hp, Ideal.Quotient.factor_mk, hx] at h
    rw [← hp]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h)

variable (I : Ideal E) (l : E →ₐ[A] AdicCompletion J P)
  (hl : ∀ r ∈ I, AdicCompletion.evalOneₐ J (l r) = 0)

/-- The lift evaluated at a finite power, retaining base A. -/
def projection (m : ℕ) : E →ₐ[A] P ⧸ J ^ m :=
  ((AdicCompletion.evalₐ J m).restrictScalars A).comp l

include hl in
/-- The entire augmentation ideal maps into the variable ideal on every quotient. -/
theorem projection_ideal_le (m : ℕ) :
    I.map (projection J l m).toRingHom ≤ J.map (Ideal.Quotient.mk (J ^ m)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  exact eval_mem_map_of_evalOne_zero J m (l r) (hl r hr)

include hl in
/-- ALL augmentation powers vanish in their corresponding finite target quotients. -/
theorem projection_pow_zero (m : ℕ) {r : E} (hr : r ∈ I ^ m) : projection J l m r = 0 := by
  have h : (I ^ m).map (projection J l m).toRingHom ≤ ⊥ := by
    rw [Ideal.map_pow]
    calc
      I.map (projection J l m).toRingHom ^ m ≤ (J.map (Ideal.Quotient.mk (J ^ m))) ^ m :=
        pow_le_pow_left' (projection_ideal_le J I l hl m) m
      _ = (J ^ m).map (Ideal.Quotient.mk (J ^ m)) := (Ideal.map_pow _ _ _).symm
      _ = ⊥ := Ideal.map_quotient_self _
  exact Ideal.mem_bot.mp (h (Ideal.mem_map_of_mem _ hr))

/-- The lift descends to every power quotient, including power zero. -/
def quotientMap (m : ℕ) : E ⧸ I ^ m →ₐ[A] P ⧸ J ^ m :=
  Ideal.Quotient.liftₐ (I ^ m) (projection J l m)
    (fun _ hr => projection_pow_zero J I l hl m hr)

@[simp] theorem quotientMap_mk (m : ℕ) (r : E) :
    quotientMap J I l hl m (Ideal.Quotient.mk (I ^ m) r) = AdicCompletion.evalₐ J m (l r) := rfl

/-- All descended lift maps commute with the power transitions. -/
theorem quotientMap_factor {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (quotientMap J I l hl n) =
      (quotientMap J I l hl m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro r
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ J n (l r)) =
    AdicCompletion.evalₐ J m (l r)
  exact AdicParameterComparison.factor_eval J h (l r)

/-- The completion projections make the descended lift maps a compatible family. -/
theorem projection_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      ((quotientMap J I l hl n).comp ((AdicCompletion.evalₐ I n).restrictScalars A)) =
      (quotientMap J I l hl m).comp ((AdicCompletion.evalₐ I m).restrictScalars A) := by
  apply AlgHom.ext
  intro x
  have ht := AlgHom.congr_fun (quotientMap_factor J I l hl h) (AdicCompletion.evalₐ I n x)
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (quotientMap J I l hl n (AdicCompletion.evalₐ I n x)) =
    quotientMap J I l hl m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x)) at ht
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (quotientMap J I l hl n (AdicCompletion.evalₐ I n x)) =
    quotientMap J I l hl m (AdicCompletion.evalₐ I m x)
  exact ht.trans (congrArg (quotientMap J I l hl m) (AdicParameterComparison.factor_eval I h x))

/-- The completed lift, constructed from all compatible finite quotient maps. -/
def completionMap : AdicCompletion I E →ₐ[A] AdicCompletion J P :=
  AdicCompletion.liftAlgHom J
    (fun m => (quotientMap J I l hl m).comp ((AdicCompletion.evalₐ I m).restrictScalars A))
    (fun h => projection_compatible J I l hl h)

@[simp] theorem completionMap_eval (m : ℕ) (x : AdicCompletion I E) :
    AdicCompletion.evalₐ J m (completionMap J I l hl x) =
      quotientMap J I l hl m (AdicCompletion.evalₐ I m x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ _ _ _

/-- All source coefficients map to the originally prescribed lift values. -/
@[simp] theorem completionMap_of (r : E) :
    completionMap J I l hl (AdicCompletion.of I E r) = l r := by
  apply AdicCompletion.ext_evalₐ
  intro m
  simp

/-- The entire family of finite projections uniquely determines the completed lift. -/
theorem completionMap_unique (f : AdicCompletion I E →ₐ[A] AdicCompletion J P)
    (hf : ∀ m x, AdicCompletion.evalₐ J m (f x) =
      quotientMap J I l hl m (AdicCompletion.evalₐ I m x)) : f = completionMap J I l hl := by
  apply AlgHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [hf, completionMap_eval]

end LocalDensityMass.LiftedAdicComparison
