import LocalDensityMass.Foundations.OrthogonalGroups.FiniteQuadraticOrders
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic

open LocalDensityMass.ClassicalCriteria.FiniteQuadraticOrders (IsSplit)
open TauCeti

namespace QuadraticForm

universe u

variable {K V : Type u} [Field K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A half-dimensional totally isotropic subspace exists exactly at maximal Witt index. -/
theorem isSplit_iff_wittIndex_eq (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (r : ℕ)
    (hr : Module.finrank K V = 2 * r) :
    IsSplit Q ↔ (formClass Q hQ).wittIndex = r := by
  have hhalf : Module.finrank K V / 2 = r := by omega
  have hbound := (formClass Q hQ).two_mul_wittIndex_le_rank
  rw [rank_formClass, hr] at hbound
  constructor
  · rintro ⟨W, hw, hzero⟩
    have hW : Q.IsTotallyIsotropic W := fun v hv => hzero ⟨v, hv⟩
    have hle := hW.finrank_le_wittIndex hQ
    rw [hw, hhalf] at hle
    omega
  · intro h
    obtain ⟨W, _, hW, hw⟩ :=
      (QuadraticMap.isTotallyIsotropic_bot (Q := Q)).exists_le_finrank_eq_wittIndex hQ
    exact ⟨W, hw.trans (h.trans hhalf.symm), fun w => hW.apply_eq_zero w.property⟩

/-- In even dimension the split predicate is equivalent to an isometry with a sum of planes. -/
theorem isSplit_iff_equivalent_hyperbolicPresentation (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (r : ℕ) (hr : Module.finrank K V = 2 * r) :
    IsSplit Q ↔ Q.Equivalent (presentedForm (hyperbolicPresentation K r)) := by
  rw [isSplit_iff_wittIndex_eq Q hQ r hr, ← formClass_eq_iff Q hQ _
    (nondegenerate_presentedForm _), formClass_presentedForm, mk_hyperbolicPresentation]
  constructor
  · intro h
    have hrank := (formClass Q hQ).rank_eq_two_mul_wittIndex_add
    rw [rank_formClass, hr, h] at hrank
    have hpart : (formClass Q hQ).anisotropicPart = 0 :=
      RegularFormClass.rank_eq_zero_iff.mp (by omega)
    have hdecomp := (formClass Q hQ).wittDecomposition
    simpa only [h, hpart, add_zero] using hdecomp
  · intro h
    exact RegularFormClass.wittIndex_eq RegularFormClass.anisotropic_zero
      (by rwa [add_zero])

end QuadraticForm

namespace TauCeti.RegularFormClass

variable {K : Type*} [Field K] [Invertible (2 : K)]

private theorem signedDiscr_anisotropicPart (c : RegularFormClass K) :
    c.anisotropicPart.signedDiscr = c.signedDiscr := by
  have h := congrArg RegularFormClass.signedDiscr c.wittDecomposition
  rw [signedDiscr_nsmul_hyperbolicClass_add] at h
  exact h.symm

private theorem signedDiscr_ne_zero_of_anisotropic_rank_two {a : RegularFormClass K}
    (ha : a.Anisotropic) (hr : a.rank = 2) : a.signedDiscr ≠ 0 := by
  intro h
  have hd : a.discr = squareClass (-1 : Kˣ) := by
    rw [discr_eq_sign_add_signedDiscr, hr, h, Nat.choose_self, one_nsmul] <;>
      exact add_zero (squareClass (-1 : Kˣ))
  have he := eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one hr hd
  have hw := wittIndex_eq_zero_iff.mpr ha
  rw [he, wittIndex_hyperbolicClass] at hw
  exact Nat.one_ne_zero hw

/-- In even rank, a regular class with anisotropic rank at most two is split exactly when its
signed discriminant is trivial. -/
theorem wittIndex_eq_iff_signedDiscr_eq_zero (c : RegularFormClass K) (r : ℕ)
    (hr : c.rank = 2 * r) (ha : c.anisotropicPart.rank ≤ 2) :
    c.wittIndex = r ↔ c.signedDiscr = 0 := by
  have hdim := c.rank_eq_two_mul_wittIndex_add
  rw [hr] at hdim
  rw [← signedDiscr_anisotropicPart c]
  constructor
  · intro h
    have hpart : c.anisotropicPart = 0 := rank_eq_zero_iff.mp (by omega)
    rw [hpart, signedDiscr_zero]
  · intro h
    have hne : c.anisotropicPart.rank ≠ 2 := fun he =>
      signedDiscr_ne_zero_of_anisotropic_rank_two c.anisotropic_anisotropicPart he h
    omega

end TauCeti.RegularFormClass
