import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedScheme
import LocalDensityMass.Geometry.Components.OddComponents.TwistFixedBaseChange
import LocalDensityMass.Geometry.Components.OddComponents.TwistResidueCoordinateBaseChange

/-! The fixed residue coordinates of the integral descended scheme. -/

noncomputable section
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

private def twistFixedConjugacy {k X Y : Type*}
    [CommRing k] [CommRing X] [CommRing Y] [Algebra k X] [Algebra k Y]
    (e : X ≃ₐ[k] Y) (f : X →ₐ[k] X) (g : Y →ₐ[k] Y)
    (h : g.comp e.toAlgHom = e.toAlgHom.comp f) :
    AlgHom.equalizer f (AlgHom.id k X) ≃ₐ[k] AlgHom.equalizer g (AlgHom.id k Y) := by
  have hpoint (x : X) : g (e x) = e (f x) := AlgHom.congr_fun h x
  let fixedX := AlgHom.equalizer f (AlgHom.id k X)
  let fixedY := AlgHom.equalizer g (AlgHom.id k Y)
  let forward : fixedX →ₐ[k] fixedY :=
    AlgHom.codRestrict (e.toAlgHom.comp fixedX.val) fixedY (by
      intro s
      apply (AlgHom.mem_equalizer g (AlgHom.id k Y) _).mpr
      change g (e (s : X)) = e (s : X)
      have hs : f (s : X) = (s : X) :=
        (AlgHom.mem_equalizer f (AlgHom.id k X) _).mp s.property
      exact (hpoint s).trans (congrArg e hs))
  refine AlgEquiv.ofBijective forward ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hxy)
  · intro y
    let x := e.symm (y : Y)
    have hx : e x = (y : Y) := e.apply_symm_apply _
    have hy : g (y : Y) = (y : Y) :=
      (AlgHom.mem_equalizer g (AlgHom.id k Y) _).mp y.property
    have hf : f x = x := e.injective
      ((hpoint x).symm.trans ((congrArg g hx).trans (hy.trans hx.symm)))
    refine ⟨⟨x, (AlgHom.mem_equalizer f (AlgHom.id k X) _).mpr hf⟩, Subtype.ext hx⟩

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "M" => multiHyperbolicSum D L t
local notation "O" => componentResidueRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance descendedTwistFixedRingResidueRing : CommRing O := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance descendedTwistFixedRingResidueAlgebra : Algebra κ O := (M).componentResidueRingAlgebra D m

/-- The coordinate ring of Pκ is the fixed algebra of the residue
action over the quadratic residue algebra. -/
def twistDescendedResidueRingEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
    letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
    letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
    letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
    (κ ⊗[A] latticeTwistDescendedRing D L t m τ) ≃ₐ[κ]
      AlgHom.equalizer (twistResidueCoordinateAction D L t m τ)
        (AlgHom.id κ (Bκ ⊗[κ] O)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] O) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] O) := Algebra.TensorProduct.instAlgebra
  let R := ((multiHyperbolicSum D L t).geometricDilatationStage D m).carrier
  let r := twistInvolutionIntegralLift D L t m
  let f := latticeTwistCoordinateAction D L t m τ
  let e := twistCoordinateScalarEquiv D L t m τ
  let fixedBaseChange :=
    twistFixedBaseChangeEquiv (K := κ) τ (isUnit_twistDelta τ D) f
      (twistCoordinateAction_algebraMap R r τ)
      (twistCoordinateAction_dilatation_involutive D L t m τ)
  exact fixedBaseChange.trans
    (twistFixedConjugacy e _ _ (twistResidueCoordinateAction_baseChange D L t m τ))

end LocalDensityMass.BasedLattice
