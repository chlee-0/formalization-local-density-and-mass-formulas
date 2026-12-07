import LocalDensityMass.Foundations.LocalFields.AdicQuotientAutomorphism

/-! Compatible quotient equivalences construct a true completion inverse.
The forward completed map and all its projection values remain unchanged. -/
noncomputable section
namespace LocalDensityMass.AdicCompletionCoordinateEquiv
universe u
variable {A P E : Type u} [CommRing A] [CommRing P] [CommRing E]
  [Algebra A P] [Algebra A E]
variable (J : Ideal P) (I : Ideal E)
  (q : (m : ℕ) → P ⧸ J ^ m →ₐ[A] E ⧸ I ^ m)
  (hq : ∀ {m n} (h : m ≤ n),
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (q n) =
      (q m).comp (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)))
  (hb : ∀ m, Function.Bijective (q m))

/-- The entire quotient map as an equivalence, preserving every forward class. -/
def quotientEquiv (m : ℕ) : (P ⧸ J ^ m) ≃ₐ[A] (E ⧸ I ^ m) := AlgEquiv.ofBijective (q m) (hb m)

include hq in
/-- The corrected inverses commute with every power transition. -/
theorem inverse_factor {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp (quotientEquiv J I q hb n).symm.toAlgHom =
      (quotientEquiv J I q hb m).symm.toAlgHom.comp
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)) := by
  apply AlgHom.ext
  intro x
  apply (quotientEquiv J I q hb m).injective
  have ht := AlgHom.congr_fun (hq h) ((quotientEquiv J I q hb n).symm x)
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
    (q n ((quotientEquiv J I q hb n).symm x)) =
      q m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) ((quotientEquiv J I q hb n).symm x)) at ht
  have hs := congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right h))
    ((quotientEquiv J I q hb n).apply_symm_apply x)
  exact (ht.symm.trans hs).trans
    ((quotientEquiv J I q hb m).apply_symm_apply
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x)).symm

include hq in
/-- Inverse quotients and projections form the entire compatible inverse family. -/
theorem inverse_projection_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h)).comp
      ((quotientEquiv J I q hb n).symm.toAlgHom.comp ((AdicCompletion.evalₐ I n).restrictScalars A)) =
      (quotientEquiv J I q hb m).symm.toAlgHom.comp ((AdicCompletion.evalₐ I m).restrictScalars A) := by
  apply AlgHom.ext
  intro x
  have ht := AlgHom.congr_fun (inverse_factor J I q hq hb h) (AdicCompletion.evalₐ I n x)
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) ((quotientEquiv J I q hb n).symm _) =
    (quotientEquiv J I q hb m).symm (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) _) at ht
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) ((quotientEquiv J I q hb n).symm _) = _
  exact ht.trans (congrArg (quotientEquiv J I q hb m).symm (AdicParameterComparison.factor_eval I h x))

/-- The corrected true completed inverse uses every finite quotient inverse. -/
def inverseMap : AdicCompletion I E →ₐ[A] AdicCompletion J P :=
  AdicCompletion.liftAlgHom J
    (fun m => (quotientEquiv J I q hb m).symm.toAlgHom.comp ((AdicCompletion.evalₐ I m).restrictScalars A))
    (fun h => inverse_projection_compatible J I q hq hb h)

@[simp] theorem inverseMap_eval (m : ℕ) (x : AdicCompletion I E) :
    AdicCompletion.evalₐ J m (inverseMap J I q hq hb x) =
      (quotientEquiv J I q hb m).symm (AdicCompletion.evalₐ I m x) :=
  AdicCompletion.evalₐ_liftAlgHom J
    (fun m => (quotientEquiv J I q hb m).symm.toAlgHom.comp ((AdicCompletion.evalₐ I m).restrictScalars A))
    (fun h => inverse_projection_compatible J I q hq hb h) m x

variable (F : AdicCompletion J P →ₐ[A] AdicCompletion I E)
  (hF : ∀ m x, AdicCompletion.evalₐ I m (F x) = q m (AdicCompletion.evalₐ J m x))

include hF in
/-- The entire forward/inverse completion composition is literally identity. -/
theorem forward_inverse : F.comp (inverseMap J I q hq hb) = AlgHom.id A _ := by
  apply AlgHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro m
  change AdicCompletion.evalₐ I m (F (inverseMap J I q hq hb x)) = AdicCompletion.evalₐ I m x
  rw [hF, inverseMap_eval]
  exact (quotientEquiv J I q hb m).apply_symm_apply _

include hF in
/-- The entire corrected inverse/forward completion composition is literally identity. -/
theorem inverse_forward : (inverseMap J I q hq hb).comp F = AlgHom.id A _ := by
  apply AlgHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro m
  change AdicCompletion.evalₐ J m (inverseMap J I q hq hb (F x)) = AdicCompletion.evalₐ J m x
  rw [inverseMap_eval, hF]
  exact (quotientEquiv J I q hb m).symm_apply_apply _

/-- The completed coordinate equivalence preserves the same forward map. -/
def equiv : AdicCompletion J P ≃ₐ[A] AdicCompletion I E :=
  AlgEquiv.ofAlgHom F (inverseMap J I q hq hb)
    (forward_inverse J I q hq hb F hF) (inverse_forward J I q hq hb F hF)

end LocalDensityMass.AdicCompletionCoordinateEquiv
