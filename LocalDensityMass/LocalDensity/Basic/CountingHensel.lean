/-
Copyright 2026 Jonathan Hanke. Licensed under the Apache License, Version 2.0.
The counting Hensel recurrence is in Hanke’s
`QuadFormsKB.LocalDensity.FormDensityHensel`.
-/
import QuadFormsKB.LocalDensity.FormDensityHensel
import LocalDensityMass.LocalDensity.Basic.CountingSupport

namespace LocalDensityMass.Hanke.DVR

/-- Both residue-field sizes are defined as `Nat.card (IsLocalRing.ResidueField R)`. -/
theorem quadFormsKB_q_eq (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    QuadFormsKB.LocalDensity.DVR.q R = q R := rfl

end LocalDensityMass.Hanke.DVR
