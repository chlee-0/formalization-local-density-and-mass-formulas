import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedQuotientLeftCoaction
import LocalDensityMass.Geometry.Components.OddComponents.TwistCoactionCounit

/-! The left counit law on the complement quotient. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

universe u

section Counit

variable {k H T U B : Type u} [CommRing k] [CommRing H] [CommRing T]
  [CommRing U] [CommRing B] [Algebra k H] [Algebra k T] [Algebra k U] [Algebra k B]

/-- Apply the identity-group counit in the first tensor factor. -/
def leftCoactionCounit (ε : H →ₐ[k] k) : H ⊗[k] T →ₐ[k] T :=
  Algebra.TensorProduct.lift ((Algebra.ofId k T).comp ε) (AlgHom.id k T)
    (fun _ _ => Commute.all _ _)

private theorem leftCoactionCounit_tmul (ε : H →ₐ[k] k) (a : H) (x : T) :
    leftCoactionCounit ε (a ⊗ₜ[k] x) = algebraMap k T (ε a) * x := by
  rw [leftCoactionCounit, Algebra.TensorProduct.lift_tmul]
  rfl

private theorem leftCoactionCounit_natural (ε : H →ₐ[k] k) (u : T →ₐ[k] U) :
    (leftCoactionCounit ε).comp (Algebra.TensorProduct.map (AlgHom.id k H) u) =
      u.comp (leftCoactionCounit ε) := by
  apply Algebra.TensorProduct.ext'
  intro a x
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    leftCoactionCounit_tmul, map_mul, u.commutes]

private theorem scalarLeftCoaction_counit (ε : H →ₐ[k] k) (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : (leftCoactionCounit ε).comp Δ = AlgHom.id k H) :
    (leftCoactionCounit ε).comp (scalarLeftCoaction (B := B) Δ) = AlgHom.id k (B ⊗[k] H) := by
  let j : H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeRight
  apply Algebra.TensorProduct.ext'
  intro b x
  have hx : leftCoactionCounit ε (Algebra.TensorProduct.map (AlgHom.id k H) j (Δ x)) =
      (1 : B) ⊗ₜ[k] x := by
    calc
      _ = j (leftCoactionCounit ε (Δ x)) :=
        AlgHom.congr_fun (leftCoactionCounit_natural ε j) (Δ x)
      _ = j x := congrArg j (AlgHom.congr_fun hΔ x)
      _ = _ := rfl
  simp only [AlgHom.comp_apply, scalarLeftCoaction_tmul, map_mul,
    leftCoactionCounit_tmul, map_one, one_mul, AlgHom.id_apply]
  change (b ⊗ₜ[k] (1 : H)) *
    leftCoactionCounit ε (Algebra.TensorProduct.map (AlgHom.id k H) j (Δ x)) = _
  rw [hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem quotientLeftCoaction_counit
    (ε : H →ₐ[k] k) (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : (leftCoactionCounit ε).comp Δ = AlgHom.id k H)
    (g : (B ⊗[k] H) →ₐ[k] B ⊗[k] H) (j : T ≃ₐ[k] twistFixed g)
    (d : T →ₐ[k] H ⊗[k] T)
    (hd : (Algebra.TensorProduct.map (AlgHom.id k H) ((twistFixed g).val.comp j.toAlgHom)).comp d =
      (scalarLeftCoaction Δ).comp ((twistFixed g).val.comp j.toAlgHom)) :
    (leftCoactionCounit ε).comp d = AlgHom.id k T := by
  let u := (twistFixed g).val.comp j.toAlgHom
  have hu : Function.Injective u := Subtype.val_injective.comp j.injective
  apply AlgHom.ext
  intro x
  apply hu
  calc
    _ = leftCoactionCounit ε (Algebra.TensorProduct.map (AlgHom.id k H) u (d x)) :=
      (AlgHom.congr_fun (leftCoactionCounit_natural ε u) (d x)).symm
    _ = leftCoactionCounit ε (scalarLeftCoaction Δ (u x)) :=
      congrArg (leftCoactionCounit ε) (AlgHom.congr_fun hd x)
    _ = _ := AlgHom.congr_fun (scalarLeftCoaction_counit (B := B) ε Δ hΔ) (u x)

end Counit

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance quotientCounitIdentityRing : CommRing Q := inferInstance
local instance quotientCounitIdentityAlgebra : Algebra κ Q := inferInstance
local instance quotientCounitIdentityGroup :
    GrpObj (AffineEtaleReduction.affine (A := κ) Q) :=
  (multiHyperbolicSum D L t).identityKernelGroup D m

set_option maxHeartbeats 600000 in
/-- The quotient coaction has the counit of the identity group. -/
def twistDescendedQuotientLeftCoactionCounit :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : CommRing (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Q ⊗[κ] (Bκ ⊗[κ] Q)) := Algebra.TensorProduct.instAlgebra
  let j := @twistDescendedIdentityQuotientEquiv A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let d := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let square := @twistDescendedQuotientLeftCoactionCompInclusion A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let ε := AffineEtaleReduction.counit (A := κ) Q
  let Δ := AffineEtaleReduction.comultiplication (A := κ) Q
  let hΔ := comultiplication_counit_left Q
  fun hm hR => quotientLeftCoaction_counit ε Δ hΔ _ (j hm hR) (d hm hR) (square hm hR)

end LocalDensityMass.BasedLattice
