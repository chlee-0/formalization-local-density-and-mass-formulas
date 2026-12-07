/-
Copyright (c) 2024 Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu
-/
import Mathlib.RingTheory.Valuation.LocalSubring

namespace LocalDensityMass.ValuationDomination

variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K]

/-- A map from a local ring to a field factors locally through a valuation subring. -/
theorem exists_local_valuation_factor [IsLocalRing R] (f : R →+* K) :
    ∃ (A : ValuationSubring K) (h : _), IsLocalHom (f.codRestrict A.toSubring h) :=
  IsLocalRing.exists_factor_valuationRing f

end LocalDensityMass.ValuationDomination
