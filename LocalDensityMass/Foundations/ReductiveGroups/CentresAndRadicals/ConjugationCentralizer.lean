import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ConjugationCoaction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic

/-! # The centralizer of a diagonalizable subgroup is smooth

For a commutative Hopf algebra `H` over a commutative ring `R`,
a commutative group `X` and a bialgebra map `π : H →ₐc[R] R[X]` (no injectivity or
surjectivity of `π` is assumed), the whole scheme-theoretic centralizer ideal
`BialgHom.centralizerHopfIdeal π` of TauCeti equals the coefficient ideal of the
conjugation action `conjugationCoaction π`. Both inclusions are tested on the quotient
algebras themselves through the every-algebra point characterizations; TauCeti's
`centralizerHopfIdeal_le_ker_iff_commute_of_injective` is applied with the injective algebra map
`tensorToMonoidAlgebra R X A : A ⊗[R] R[X] → A[X]` (an algebra equivalence).

Consequently the centralizer quotient is formally smooth whenever `H` is, over any base ring
and in every characteristic. It is smooth when `H` is smooth and the ideal is finitely
generated (for example when `H` is Noetherian).
-/

open WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [DecidableEq X]
variable (π : H →ₐc[R] MonoidAlgebra R X)

/-- The two ideals have the same points over every `R`-algebra. -/
theorem coefficientIdeal_le_ker_iff_centralizerHopfIdeal_le_ker {A : Type*} [CommRing A]
    [Algebra R A] (g : H →ₐ[R] A) :
    coefficientIdeal (conjugationCoaction π) ≤ RingHom.ker g ↔
      (BialgHom.centralizerHopfIdeal π).toIdeal ≤ RingHom.ker g := by
  have h := BialgHom.centralizerHopfIdeal_le_ker_iff_commute_of_injective π (toConv g)
    (tensorToMonoidAlgebra R X A) (tensorToMonoidAlgebra_injective A)
  simp only [ofConv_toConv, tensorToMonoidAlgebra_comp_includeLeft,
    tensorToMonoidAlgebra_comp_includeRight, AlgHom.mapValue_apply,
    BialgHom.mapDomain_apply] at h
  rw [coefficientIdeal_conjugationCoaction_le_ker_iff, h]
  exact Commute.symm_iff

/-- The whole TauCeti centralizer ideal is the coefficient ideal of the conjugation action. -/
theorem coefficientIdeal_conjugationCoaction_eq_centralizerHopfIdeal :
    coefficientIdeal (conjugationCoaction π) = (BialgHom.centralizerHopfIdeal π).toIdeal := by
  apply le_antisymm
  · have h := (coefficientIdeal_le_ker_iff_centralizerHopfIdeal_le_ker π
      (Ideal.Quotient.mkₐ R (BialgHom.centralizerHopfIdeal π).toIdeal)).mpr
        (Ideal.Quotient.mkₐ_ker R _).ge
    exact h.trans (Ideal.Quotient.mkₐ_ker R _).le
  · have h := (coefficientIdeal_le_ker_iff_centralizerHopfIdeal_le_ker π
      (Ideal.Quotient.mkₐ R (coefficientIdeal (conjugationCoaction π)))).mp
        (Ideal.Quotient.mkₐ_ker R _).ge
    exact h.trans (Ideal.Quotient.mkₐ_ker R _).le

/-- **Centralizer smoothness (formal).** -/
theorem formallySmooth_quotient_centralizerHopfIdeal [Algebra.FormallySmooth R H] :
    Algebra.FormallySmooth R (H ⧸ (BialgHom.centralizerHopfIdeal π).toIdeal) := by
  rw [← coefficientIdeal_conjugationCoaction_eq_centralizerHopfIdeal π]
  exact formallySmooth_quotient_coefficientIdeal_conjugationCoaction π

/-- **Centralizer smoothness**, given finite generation of the centralizer ideal. -/
theorem smooth_quotient_centralizerHopfIdeal_of_fg [Algebra.Smooth R H]
    (hI : (BialgHom.centralizerHopfIdeal π).toIdeal.FG) :
    Algebra.Smooth R (H ⧸ (BialgHom.centralizerHopfIdeal π).toIdeal) :=
  ⟨formallySmooth_quotient_centralizerHopfIdeal π, Algebra.FinitePresentation.quotient hI⟩

/-- Noetherian special case (for example `H` of finite type over a field). -/
theorem smooth_quotient_centralizerHopfIdeal [Algebra.Smooth R H] [IsNoetherianRing H] :
    Algebra.Smooth R (H ⧸ (BialgHom.centralizerHopfIdeal π).toIdeal) :=
  smooth_quotient_centralizerHopfIdeal_of_fg π (IsNoetherian.noetherian _)

end LocalDensityMass.Foundations.ReductiveGroups
