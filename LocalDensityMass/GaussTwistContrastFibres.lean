import LocalDensityMass.Geometry.Components.OddComponents.GaussTwistContrast
import LocalDensityMass.GaussBinaryFibreCounts

/-! The companion's binary fibre counts give the opposite Gauss signs on the
same auxiliary planes used in the original twist. -/

noncomputable section
open scoped BigOperators Matrix
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n)

local instance gaussTwistContrastFibresPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- Distinct Gauss averages exclude an actual integral unit Gram isometry. -/
theorem no_integralIsometry_of_not_rescaling_via_fibres
    (T : Finset ℕ) (hT : T.Nonempty) (j : ℕ) (hj : j = T.min' hT)
    (hJ : j ∉ L.rescalingIndices D) (τ : A)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    let tT : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
    ¬ ∃ P : Matrix (Fin (n+2*T.card)) (Fin (n+2*T.card)) A,
      IsUnit P ∧ Pᵀ * (multiHyperbolicSum D L tT).gram * P =
        (multiTwistedSum D L tT τ).gram := by
  dsimp only
  obtain ⟨χ,_hχ,_hG,_hH,_hTw,hne⟩ :=
    gaussSum_twist_contrast_of_binary_signs D L T hT j hj hJ τ
      (gaussSum_hyperbolicPlane_via_fibres D j) (gaussSum_twistedPlane_via_fibres D j τ hτ)
  rintro ⟨P,hP,hGram⟩
  exact hne (gaussSum_of_integralIsometry D _ _ P hP hGram _ χ)

end LocalDensityMass.BasedLattice
