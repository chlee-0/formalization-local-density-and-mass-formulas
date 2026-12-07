import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelConjugacySupport
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Solvable.Derived.Series
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence

/-! # Conjugacy of Borel subgroups (background for Milne 17.61(a))

**Borel conjugacy** (Milne, *Algebraic Groups*, 17.10; Borel, *Linear Algebraic Groups*, 11.1):
any two Borel subgroups of a finite-type affine group over an algebraically closed field are
conjugate by a rational point. The ambient group need not be smooth, reduced or connected, and
every characteristic is allowed.

Uses the public API of `TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq`.
-/

open WithConv TauCeti TauCeti.HopfIdeal

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u

/-- **Borel conjugacy** (Borel conjugacy theorem; TauCeti `Borel/Conjugacy/Existence.lean`
`IsBorelOverAlgClosed.exists_conjugate_eq`). Any two Borel subgroups of a finite-type affine
group over an algebraically closed field are conjugate by a rational point. The ambient group
need not be smooth, reduced or connected. -/
theorem isBorelOverAlgClosed_exists_conjugate_eq {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k H}
    (hI : IsBorelOverAlgClosed k H I) (hJ : IsBorelOverAlgClosed k H J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J :=
  TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq hI hJ

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
