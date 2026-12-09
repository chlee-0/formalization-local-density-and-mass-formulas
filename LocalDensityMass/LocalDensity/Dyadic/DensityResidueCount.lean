import LocalDensityMass.LocalDensity.Dyadic.FirstResiduePoints
import LocalDensityMass.LocalDensity.Dyadic.DensitySmoothPointCount
import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength

/-! First residue points and the smooth normalized count.
This sequence is not identified with the all-matrix density sequence. -/
noncomputable section
open Filter Topology
namespace LocalDensityMass
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
namespace BasedLattice
variable {F : Type u} [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Positive-level smooth counts reduce to the same residue points. -/
theorem density_Point_card_residue (r : ℕ) (hr : 0<r) :
    letI : Algebra A κ := D.reduction.toAlgebra
    Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) =
      Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) * Nat.card κ ^ ((r-1)*orthogonalDimension n) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.density_Point_card D r hr).trans
    (congrArg (fun x => x * Nat.card κ ^ ((r-1)*orthogonalDimension n))
      (L.card_FirstResiduePoints D))

/-- The smooth-model normalized count equals the factor at every positive level.
The exponent is the signed physical lattice exponent. -/
theorem density_Point_normalized (r : ℕ) (hr : 0<r) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-((r*orthogonalDimension n : ℕ) : ℤ)) *
      (Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) : ℝ) =
    (1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-(orthogonalDimension n : ℤ)) *
      (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have hq : (Nat.card κ : ℝ) ≠ 0 := by
    have hk : 0 < Nat.card κ := Nat.card_pos
    exact_mod_cast (ne_of_gt hk)
  rw [L.density_Point_card_residue D r hr]
  simp only [Nat.cast_mul,Nat.cast_pow]
  have hexp : L.physicalLatticeExponent D-(r : ℤ)*(orthogonalDimension n : ℤ)+
      ((r-1 : ℕ) : ℤ)*(orthogonalDimension n : ℤ)=
      L.physicalLatticeExponent D-(orthogonalDimension n : ℤ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hr),Nat.cast_one]
    ring
  rw [←zpow_natCast]
  simp only [Nat.cast_mul]
  calc
    _ = (1/2 : ℝ) * ((Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-(r : ℤ)*(orthogonalDimension n : ℤ)) *
        (Nat.card κ : ℝ) ^ (((r-1 : ℕ) : ℤ)*(orthogonalDimension n : ℤ))) *
        (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ) := by ring
    _ = _ := by rw [←zpow_add₀ hq,hexp]

/-- The smooth normalized sequence has the source value as its limit.
No comparison with the naive all-matrix density sequence is asserted. -/
theorem density_Point_normalized_tendsto :
    letI : Algebra A κ := D.reduction.toAlgebra
    Tendsto
      (fun r : ℕ => (1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-((r*orthogonalDimension n : ℕ) : ℤ)) *
        (Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) : ℝ))
      atTop (𝓝 ((1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-(orthogonalDimension n : ℤ)) *
        (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have he : (fun r : ℕ => (1/2 : ℝ) * (Nat.card κ : ℝ) ^
      (L.physicalLatticeExponent D-((r*orthogonalDimension n : ℕ) : ℤ)) *
      (Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) : ℝ)) =ᶠ[atTop]
      (fun _r : ℕ => (1/2 : ℝ) * (Nat.card κ : ℝ) ^
      (L.physicalLatticeExponent D-(orthogonalDimension n : ℤ)) *
      (Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) : ℝ)) :=
    (eventually_gt_atTop 0).mono (fun r hr => L.density_Point_normalized D r hr)
  exact tendsto_const_nhds.congr' he.symm
end BasedLattice
end LocalDensityMass
