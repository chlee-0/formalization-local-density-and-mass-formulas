import Mathlib.Algebra.Algebra.Hom

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

universe u

variable {O B C Z Q : Type u} [CommRing O] [CommRing B] [CommRing C]
  [CommRing Z] [CommRing Q] [Algebra O B] [Algebra O C] [Algebra O Z] [Algebra O Q]

/-- Restriction of a localized point commutes with reduction whenever the
given integral comparison is natural under that reduction. -/
theorem choFinal_lift_reduction_natural
    (q : O →ₐ[O] Q) (j : B →ₐ[O] Z)
    (y : Z →ₐ[O] O) (b : B →ₐ[O] O) (bQ : B →ₐ[O] Q)
    (hr : y.comp j = b) (hn : bQ = q.comp b) :
    (q.comp y).comp j = bQ :=
  (AlgHom.comp_assoc q y j).trans ((congrArg (fun w => q.comp w) hr).trans hn.symm)

end LocalDensityMass.Manuscript.Section08
