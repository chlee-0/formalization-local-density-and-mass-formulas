import LocalDensityMass.Geometry.Components.OddComponents.TwistAction
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedQuotientCounit
import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedQuotientCoassoc

/-! The descended quotient's left action on affine test points. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.BasedLattice

open AffineEtaleReduction

attribute [local instance] Over.cartesianMonoidalCategory

universe u

section Action

variable {k H T R : Type u}
  [CommRing k] [CommRing H] [CommRing T] [CommRing R]
  [Algebra k H] [Algebra k T] [Algebra k R]
  [GrpObj (affine (A := k) H)]

private theorem restrictedQuotientAction_coordinates (c : T →ₐ[k] H ⊗[k] T)
    (g : affine (A := k) R ⟶ affine (A := k) H)
    (p : affine (A := k) R ⟶ affine (A := k) T) :
    coordinates T (lift g p ≫ ((affineTensorIso H T).inv ≫ affineMap c)) =
      (Algebra.TensorProduct.lift (coordinates H g) (coordinates T p)
        (fun _ _ => Commute.all _ _)).comp c := by
  rw [← Category.assoc, lift_comp_affineTensorIso_inv, ← affineMap_comp,
    coordinates_affineMap]

private theorem restrictedQuotientAction_one (c : T →ₐ[k] H ⊗[k] T)
    (hc : (leftCoactionCounit (counit (A := k) H)).comp c = AlgHom.id k T)
    (p : affine (A := k) R ⟶ affine (A := k) T) :
    lift (1 : affine (A := k) R ⟶ affine (A := k) H) p ≫
      ((affineTensorIso H T).inv ≫ affineMap c) = p := by
  let ε := counit (A := k) H
  have h :
      Algebra.TensorProduct.lift ((Algebra.ofId k R).comp ε) (coordinates T p)
        (fun _ _ => Commute.all _ _) = (coordinates T p).comp (leftCoactionCounit ε) := by
    apply Algebra.TensorProduct.ext'
    intro a t
    simp only [AlgHom.comp_apply, leftCoactionCounit, Algebra.TensorProduct.lift_tmul,
      Algebra.ofId_apply, AlgHom.id_apply, map_mul, AlgHom.commutes]
  apply (coordinatesEquiv (A := k) T (T := R)).injective
  change coordinates T _ = coordinates T p
  rw [restrictedQuotientAction_coordinates, coordinates_one, h, AlgHom.comp_assoc,
    hc, AlgHom.comp_id]

private theorem restrictedQuotientAction_mul (c : T →ₐ[k] H ⊗[k] T)
    (hc : (Algebra.TensorProduct.map (AlgHom.id k H) c).comp c =
      (Algebra.TensorProduct.assoc k k k H H T).toAlgHom.comp
        ((Algebra.TensorProduct.map (comultiplication (A := k) H) (AlgHom.id k T)).comp c))
    (g h : affine (A := k) R ⟶ affine (A := k) H)
    (p : affine (A := k) R ⟶ affine (A := k) T) :
    let act := (affineTensorIso H T).inv ≫ affineMap c
    lift (g * h) p ≫ act = lift g (lift h p ≫ act) ≫ act := by
  apply (coordinatesEquiv (A := k) T (T := R)).injective
  change coordinates T _ = coordinates T _
  simp only [restrictedQuotientAction_coordinates, coordinates_mul]
  apply AlgHom.ext
  intro x
  have hx := AlgHom.congr_fun hc x
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hx ⊢
  rw [tensorLift_comp_left, tensorLift_lift_left, tensorLift_comp_right, ← hx]

end Action

variable {A F κ : Type u}
  [ringA : CommRing A] [domainA : IsDomain A] [dvrA : IsDiscreteValuationRing A]
  [completeA : IsAdicComplete (maximalIdeal A) A] [zeroA : CharZero A]
  [fieldF : Field F] [algebraF : Algebra A F] [fractionF : IsFractionRing A F]
  [fieldκ : Field κ] [finiteκ : Fintype κ] [twoκ : CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ) (m : ℕ) (τ : A)

local notation "Q" => identityKernelRing (multiHyperbolicSum D L t) D m
local notation "Bκ" => TwistRing τ ⊗[A] κ

local instance restrictedActionLawsIdentityRing : CommRing Q := inferInstance
local instance restrictedActionLawsIdentityAlgebra : Algebra κ Q := inferInstance

set_option maxHeartbeats 600000 in
private def twistRestrictedActionLawsBinding :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bκ := Algebra.TensorProduct.instCommRing
  letI : Algebra κ Bκ := Algebra.TensorProduct.rightAlgebra
  letI : CommRing (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instCommRing
  letI : Algebra κ (Bκ ⊗[κ] Q) := Algebra.TensorProduct.instAlgebra
  letI : GrpObj (affine (A := κ) Q) :=
    (multiHyperbolicSum D L t).identityKernelGroup D m
  let c := @twistDescendedQuotientLeftCoaction A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let hε := @twistDescendedQuotientLeftCoactionCounit A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  let hΔ := @twistDescendedQuotientLeftCoactionCoassoc A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR (R : Type u) [CommRing R] [Algebra κ R] =>
    And.intro (fun p => restrictedQuotientAction_one (c hm hR) (hε hm hR) (R := R) p)
      (fun g h p => restrictedQuotientAction_mul (c hm hR) (hΔ hm hR) (R := R) g h p)

/-- The descended action has the unit law on affine test schemes. -/
def twistRestrictedTorsorActionOne :=
  let binding := @twistRestrictedActionLawsBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR (R : Type u) [CommRing R] [Algebra κ R] => (binding hm hR R).1

/-- The descended action has the multiplication law on affine test schemes. -/
def twistRestrictedTorsorActionMul :=
  let binding := @twistRestrictedActionLawsBinding A F κ ringA domainA dvrA
    completeA zeroA fieldF algebraF fractionF fieldκ finiteκ twoκ n k D L t m τ
  fun hm hR (R : Type u) [CommRing R] [Algebra κ R] => (binding hm hR R).2

end LocalDensityMass.BasedLattice
