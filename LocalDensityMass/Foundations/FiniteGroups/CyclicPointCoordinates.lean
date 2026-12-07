import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! The genuine cyclic point hom and whole finite-function coordinate map.
These are integral coefficient diagrams; no field-based constant scheme group
or mu_l group-scheme morphism is substituted for the receiving ring. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj MonoidalCategory
universe u
namespace LocalDensityMass.CyclicPoint
variable {G : Type u} [Group G] (l : ℕ) [NeZero l] (g : G) (hg : orderOf g = l)

/-- Every residue label is evaluated in the same cyclic subgroup. -/
def hom : Multiplicative (ZMod l) →* G where
  toFun c := g ^ c.toAdd.val
  map_one' := by change g ^ (0 : ZMod l).val = 1; rw [ZMod.val_zero,pow_zero]
  map_mul' c d := by
    change g ^ (c.toAdd + d.toAdd).val = g ^ c.toAdd.val * g ^ d.toAdd.val
    rw [ZMod.val_add]
    calc
      _ = g ^ (c.toAdd.val + d.toAdd.val) := by
        simpa only [hg] using pow_mod_orderOf g (c.toAdd.val + d.toAdd.val)
      _ = _ := pow_add g _ _

theorem hom_generator : hom l g hg (Multiplicative.ofAdd (1 : ZMod l)) = g := by
  change g ^ (1 : ZMod l).val = g
  rw [ZMod.val_one_eq_one_mod]
  simpa only [hg,pow_one] using pow_mod_orderOf g 1

theorem hom_injective : Function.Injective (hom l g hg) := by
  intro c d h
  change c.toAdd = d.toAdd
  apply ZMod.val_injective l
  have hp : g ^ c.toAdd.val = g ^ d.toAdd.val := h
  have he := pow_inj_mod.mp hp
  rw [hg,Nat.mod_eq_of_lt (ZMod.val_lt c.toAdd),Nat.mod_eq_of_lt (ZMod.val_lt d.toAdd)] at he
  exact he

theorem hom_natural {H : Type u} [Group H] (f : G →* H) (hf : orderOf (f g) = l)
    (c : Multiplicative (ZMod l)) : hom l (f g) hf c = f (hom l g hg c) :=
  (f.map_pow g c.toAdd.val).symm
end LocalDensityMass.CyclicPoint

namespace LocalDensityMass.CyclicPointCoordinates
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Type u} [CommRing A]
  (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
  {O : Type u} [CommRing O] [Algebra A O]
  (l : ℕ) [NeZero l] (g : affine (A := A) O ⟶ affine (A := A) R) (hg : orderOf g = l)

def coefficients : R →ₐ[A] (Multiplicative (ZMod l) → O) where
  toFun r c := coordinates R (CyclicPoint.hom l g hg c) r
  map_zero' := funext fun c => map_zero (coordinates R (CyclicPoint.hom l g hg c))
  map_one' := funext fun c => map_one (coordinates R (CyclicPoint.hom l g hg c))
  map_add' r s := funext fun c => map_add (coordinates R (CyclicPoint.hom l g hg c)) r s
  map_mul' r s := funext fun c => map_mul (coordinates R (CyclicPoint.hom l g hg c)) r s
  commutes' a := funext fun c => (coordinates R (CyclicPoint.hom l g hg c)).commutes a

/-- Literal affine finite-family map over the OLD base A. No group object on
this A-scheme is asserted: the integral cyclic group lives over O. -/
def familyMap : affine (A := A) (Multiplicative (ZMod l) → O) ⟶ affine (A := A) R :=
  affineMap (coefficients R l g hg)

theorem evaluation (c : Multiplicative (ZMod l)) :
    pointsMap R (Pi.evalAlgHom A (fun _ : Multiplicative (ZMod l) => O) c)
      (familyMap R l g hg) = CyclicPoint.hom l g hg c := by
  change affineMap _ ≫ affineMap _ = _
  rw [← affineMap_comp]
  exact affineMap_coordinates R _

def productCoefficients : (Multiplicative (ZMod l) → O) →ₐ[A]
    (Multiplicative (ZMod l) × Multiplicative (ZMod l) → O) where
  toFun f p := f (p.1 * p.2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def inverseCoefficients : (Multiplicative (ZMod l) → O) →ₐ[A] (Multiplicative (ZMod l) → O) where
  toFun f c := f c⁻¹
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def pairLeft : (Multiplicative (ZMod l) → O) →ₐ[A]
    (Multiplicative (ZMod l) × Multiplicative (ZMod l) → O) where
  toFun f p := f p.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def pairRight : (Multiplicative (ZMod l) → O) →ₐ[A]
    (Multiplicative (ZMod l) × Multiplicative (ZMod l) → O) where
  toFun f p := f p.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def pairEvaluation : R ⊗[A] R →ₐ[A]
    (Multiplicative (ZMod l) × Multiplicative (ZMod l) → O) :=
  Algebra.TensorProduct.lift
    ((pairLeft (A := A) (O := O) l).comp (coefficients R l g hg))
    ((pairRight (A := A) (O := O) l).comp (coefficients R l g hg))
    (fun _ _ => Commute.all _ _)

theorem pairEvaluation_apply (w : R ⊗[A] R) (c d : Multiplicative (ZMod l)) :
    pairEvaluation R l g hg w (c,d) =
      Algebra.TensorProduct.lift (coordinates R (CyclicPoint.hom l g hg c))
        (coordinates R (CyclicPoint.hom l g hg d)) (fun _ _ => Commute.all _ _) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul r s => simp only [pairEvaluation,Algebra.TensorProduct.lift_tmul,pairLeft,pairRight,AlgHom.comp_apply,coefficients,AlgHom.coe_mk,
      RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Pi.mul_apply] <;> rfl

/-- Entire multiplication coordinate square, rather than pointwise values alone. -/
theorem multiplication :
    (pairEvaluation R l g hg).comp (comultiplication (A := A) R) =
      (productCoefficients (A := A) (O := O) l).comp (coefficients R l g hg) := by
  ext r p
  rcases p with ⟨c,d⟩
  rw [AlgHom.comp_apply,pairEvaluation_apply]
  calc
    _ = coordinates R (CyclicPoint.hom l g hg c * CyclicPoint.hom l g hg d) r :=
      (congrArg (fun f => f r) (coordinates_mul R (CyclicPoint.hom l g hg c)
        (CyclicPoint.hom l g hg d))).symm
    _ = _ := by rw [← (CyclicPoint.hom l g hg).map_mul]; rfl

theorem unit :
    (Pi.evalAlgHom A (fun _ : Multiplicative (ZMod l) => O) 1).comp (coefficients R l g hg) =
      (Algebra.ofId A O).comp (counit (A := A) R) := by
  change coordinates R (CyclicPoint.hom l g hg 1) = _
  rw [map_one,coordinates_one]

theorem inverse :
    (inverseCoefficients (A := A) (O := O) l).comp (coefficients R l g hg) =
      (coefficients R l g hg).comp (coinverse (A := A) R) := by
  ext r c
  change coordinates R (CyclicPoint.hom l g hg c⁻¹) r = _
  rw [map_inv,coordinates_inv]
  rfl

def scalarCoefficients {T : Type u} [CommRing T] [Algebra A T] (ρ : O →ₐ[A] T) :
    (Multiplicative (ZMod l) → O) →ₐ[A] (Multiplicative (ZMod l) → T) where
  toFun f c := ρ (f c)
  map_zero' := funext fun _ => map_zero ρ
  map_one' := funext fun _ => map_one ρ
  map_add' f h := funext fun c => map_add ρ (f c) (h c)
  map_mul' f h := funext fun c => map_mul ρ (f c) (h c)
  commutes' a := funext fun _ => ρ.commutes a

/-- The scalar map retains every cyclic coefficient. Its target order
is explicit. No order reflection along a noninjective reduction is assumed. -/
theorem scalar {T : Type u} [CommRing T] [Algebra A T] (ρ : O →ₐ[A] T)
    (hρ : orderOf (pointsMap R ρ g) = l) :
    (scalarCoefficients l ρ).comp (coefficients R l g hg) =
      coefficients R l (pointsMap R ρ g) hρ := by
  ext r c
  change ρ (coordinates R (CyclicPoint.hom l g hg c) r) =
    coordinates R (CyclicPoint.hom l (pointsMap R ρ g) hρ c) r
  have h := congrArg (fun p => coordinates R p r)
    (CyclicPoint.hom_natural l g hg (pointsMap R ρ) hρ c)
  simpa only [pointsMap,MonoidHom.coe_mk,OneHom.coe_mk,coordinates_comp,AlgHom.comp_apply]
    using h.symm
end LocalDensityMass.CyclicPointCoordinates
