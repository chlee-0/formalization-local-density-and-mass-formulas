import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildComplex
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildIntegral
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildGroupAlgebra

/-!
# Hochschild vanishing in the split case of Conrad, Remark B.2.4

These are the two coboundary statements used in Corollary B.3.5, p. 292,
by way of Corollary B.2.6. The manuscript invokes B.3.5 in the proof of
the proof of unipotence of the reduced kernel.
-/

open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.Hochschild

universe u v w

variable {A : Type u} {M : Type v} {V : Type w}
variable [CommRing A] [CommGroup M] [AddCommGroup V] [Module A V]
variable [Comodule A (MonoidAlgebra A M) V]

/-- The Hochschild `H¹` of `D_S(M)` vanishes on every right comodule. -/
theorem diagonalizable_oneCocycle_isCoboundary
    (z : C1 A (MonoidAlgebra A M) V) (hz : d1 z = 0) :
    ∃ v : V, d0 (A := A) (B := MonoidAlgebra A M) (V := V) v = z :=
  oneCocycle_isCoboundary (groupAlgebraIntegral A M) z hz

/-- The Hochschild `H²` of `D_S(M)` vanishes on every right comodule. -/
theorem diagonalizable_twoCocycle_isCoboundary
    (z : C2 A (MonoidAlgebra A M) V) (hz : d2 z = 0) :
    ∃ y : C1 A (MonoidAlgebra A M) V, d1 y = z :=
  twoCocycle_isCoboundary (groupAlgebraIntegral A M) z hz

end LocalDensityMass.Foundations.ConradB35.Hochschild
