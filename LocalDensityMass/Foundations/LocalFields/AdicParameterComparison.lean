import LocalDensityMass.Foundations.AffineGeometry.Coordinates.SpecialIdentityCoordinates

/-! Quotient and completion maps for ideal-preserving parameters.
No injectivity, surjectivity or coordinate-model hypothesis is used. -/
noncomputable section
namespace LocalDensityMass.AdicParameterComparison
universe u
variable {A P E : Type u} [CommRing A] [CommRing P] [CommRing E]
  [Algebra A P] [Algebra A E]
variable (J : Ideal P) (I : Ideal E) (q : P →ₐ[A] E)
  (hq : J.map q.toRingHom ≤ I)

/-- The literal parameter map descends through every adic power, including zero. -/
def quotientMap (m : ℕ) : P ⧸ J ^ m →ₐ[A] E ⧸ I ^ m :=
  Ideal.Quotient.liftₐ (J ^ m) ((Ideal.Quotient.mkₐ A (I ^ m)).comp q) (by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hp' := Ideal.mem_map_of_mem q.toRingHom hp
    rw [Ideal.map_pow] at hp'
    exact (pow_le_pow_left' hq m) hp')

@[simp] theorem quotientMap_mk (m : ℕ) (p : P) :
    quotientMap J I q hq m (Ideal.Quotient.mk (J ^ m) p) =
      Ideal.Quotient.mk (I ^ m) (q p) := rfl

/-- All quotient maps commute with the power transition maps. -/
theorem quotientMap_factor {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      (quotientMap J I q hq n) =
    (quotientMap J I q hq m).comp
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) := by
  apply Ideal.Quotient.algHom_ext
  ext p
  simp [AlgHom.comp_apply]

/-- Completion projections retain the same literal ideal-power transition. -/
theorem factor_eval {m n : ℕ} (h : m ≤ n) (x : AdicCompletion J P) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ J n x) =
      AdicCompletion.evalₐ J m x := by
  induction x using AdicCompletion.induction_on with
  | h f =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa [Ideal.smul_top_eq_map] using SModEq.sub_mem.mp (f.property h).symm

/-- The quotient parameter maps form a compatible family on the completion. -/
theorem projection_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      ((quotientMap J I q hq n).comp ((AdicCompletion.evalₐ J n).restrictScalars A)) =
    (quotientMap J I q hq m).comp ((AdicCompletion.evalₐ J m).restrictScalars A) := by
  apply AlgHom.ext
  intro x
  have hq' := AlgHom.congr_fun (quotientMap_factor J I q hq h)
    (AdicCompletion.evalₐ J n x)
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (quotientMap J I q hq n _) =
    quotientMap J I q hq m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) _) at hq'
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
    (quotientMap J I q hq n (AdicCompletion.evalₐ J n x)) =
      quotientMap J I q hq m (AdicCompletion.evalₐ J m x)
  exact hq'.trans (congrArg (quotientMap J I q hq m) (factor_eval J h x))

/-- The canonical map between the two adic completions. -/
def completionMap : AdicCompletion J P →ₐ[A] AdicCompletion I E :=
  AdicCompletion.liftAlgHom I
    (fun m => (quotientMap J I q hq m).comp ((AdicCompletion.evalₐ J m).restrictScalars A))
    (fun h => projection_compatible J I q hq h)

/-- Every projection of the completed parameter map is the literal quotient map. -/
@[simp] theorem completionMap_eval (m : ℕ) (x : AdicCompletion J P) :
    AdicCompletion.evalₐ I m (completionMap J I q hq x) =
      quotientMap J I q hq m (AdicCompletion.evalₐ J m x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ _ _ _

/-- The completed map retains every coefficient. -/
@[simp] theorem completionMap_of (p : P) :
    completionMap J I q hq (AdicCompletion.of J P p) = AdicCompletion.of I E (q p) := by
  apply AdicCompletion.ext_evalₐ
  intro m
  simp

/-- The parameter map on the entire augmentation quotient. -/
def residueMap : P ⧸ J →ₐ[A] E ⧸ I :=
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ A I).comp q) (by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hq (Ideal.mem_map_of_mem q.toRingHom hp)))

@[simp] theorem residueMap_mk (p : P) :
    residueMap J I q hq (Ideal.Quotient.mk J p) = Ideal.Quotient.mk I (q p) := rfl

/-- The completed map preserves the entire first projection, not just variables. -/
theorem completionMap_evalOne (x : AdicCompletion J P) :
    AdicCompletion.evalOneₐ I (completionMap J I q hq x) =
      residueMap J I q hq (AdicCompletion.evalOneₐ J x) := by
  have hfactor (y : P ⧸ J ^ 1) :
      Ideal.Quotient.factor (show I ^ 1 ≤ I by simp) (quotientMap J I q hq 1 y) =
        residueMap J I q hq (Ideal.Quotient.factor (show J ^ 1 ≤ J by simp) y) := by
    induction y using Quotient.inductionOn' with
    | h p =>
      change Ideal.Quotient.factor _ (quotientMap J I q hq 1 (Ideal.Quotient.mk _ p)) =
        residueMap J I q hq (Ideal.Quotient.factor _ (Ideal.Quotient.mk _ p))
      rw [quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, residueMap_mk]
  rw [← AdicCompletion.factorₐ_evalₐ_one I, completionMap_eval, hfactor,
    AdicCompletion.factorₐ_evalₐ_one J]

/-- All projections uniquely determine this map, without a coordinate inverse. -/
theorem completionMap_unique (f : AdicCompletion J P →ₐ[A] AdicCompletion I E)
    (hf : ∀ m x, AdicCompletion.evalₐ I m (f x) =
      quotientMap J I q hq m (AdicCompletion.evalₐ J m x)) :
    f = completionMap J I q hq := by
  apply AlgHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [hf, completionMap_eval]

end LocalDensityMass.AdicParameterComparison
