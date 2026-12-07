import LocalDensityMass.Foundations.FlatDescent.StableTensorAlgebra
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Group.Units.Hom

/-! The formal monoid 1+Ttilde and its two-sided units. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A

/-- First-coordinate-one slice. No identity is asserted inside Ttilde. -/
def unitMonoid : Submonoid (Unitization R (R ⊗[A] L.stableEnd D)) where
  carrier := {g | g.fst=1}
  one_mem' := Unitization.fst_one
  mul_mem' := by
    intro g h hg hh
    change (g*h).fst=1
    rw [Unitization.fst_mul,hg,hh,one_mul]

/-- The element 1+X in the unitization. -/
def unitMonoidPoint (X : R ⊗[A] L.stableEnd D) : L.unitMonoid D R :=
  ⟨Unitization.mk (1,X),rfl⟩

/-- Affine tensor coordinates give the entire monoid carrier. -/
def unitMonoidPointEquiv :
    (R ⊗[A] L.stableEnd D) ≃ L.unitMonoid D R where
  toFun := L.unitMonoidPoint D R
  invFun g := g.val.snd
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply Unitization.toProd_injective
    exact Prod.ext (Eq.symm g.property) rfl

/-- Exact multiplication (1+X)(1+Y)=1+(X+Y+XY). -/
theorem unitMonoidPoint_mul (X Y : R ⊗[A] L.stableEnd D) :
    L.unitMonoidPoint D R X*L.unitMonoidPoint D R Y=
      L.unitMonoidPoint D R (X+Y+X*Y) := by
  apply Subtype.ext
  apply Unitization.toProd_injective
  apply Prod.ext
  · change (1:R)*1=1
    exact one_mul 1
  · change (1:R) • Y+(1:R) • X+X*Y=X+Y+X*Y
    simp only [one_smul]
    abel

/-- Unitization extension of the non-unital matrix hom. -/
def unitizationMatrix :
    Unitization R (R ⊗[A] L.stableEnd D) →ₐ[R] Matrix (Fin n) (Fin n) R :=
  Unitization.lift (L.stableTensorMatrixNonUnitalAlgHom D R)

/-- The matrix map on the whole formal monoid. -/
def unitMonoidMatrix : L.unitMonoid D R →* Matrix (Fin n) (Fin n) R :=
  (L.unitizationMatrix D R).toRingHom.toMonoidHom.comp
    (L.unitMonoid D R).subtype

/-- The entire image is the literal 1+matrix(X), for every receiver. -/
theorem unitMonoidMatrix_coordinates (g : L.unitMonoid D R) :
    L.unitMonoidMatrix D R g=
      1+L.stableTensorMatrix D R g.val.snd := by
  change algebraMap R (Matrix (Fin n) (Fin n) R) g.val.fst+
    L.stableTensorMatrix D R g.val.snd=_
  have hg : g.val.fst=1 := g.property
  rw [hg,map_one]

/-- Only flat receivers identify the formal monoid with its matrix subset. -/
theorem unitMonoidMatrix_injective [Module.Flat A R] :
    Function.Injective (L.unitMonoidMatrix D R) := by
  intro g h he
  have hs : g.val.snd=h.val.snd := by
    apply L.stableTensorMatrix_injective D R
    have hm : (1:Matrix (Fin n) (Fin n) R)+L.stableTensorMatrix D R g.val.snd=
        1+L.stableTensorMatrix D R h.val.snd := by
      simpa only [L.unitMonoidMatrix_coordinates D R] using he
    exact add_left_cancel hm
  have hg : g.val.fst=1 := g.property
  have hh : h.val.fst=1 := h.property
  apply Subtype.ext
  apply Unitization.toProd_injective
  exact Prod.ext (hg.trans hh.symm) hs

/-- Source Mstar is the two-sided unit group of the monoid. -/
abbrev stableTensorUnits := (L.unitMonoid D R)ˣ

/-- The units map to invertible matrices, retaining both inverse identities. -/
def stableTensorUnitMatrix : L.stableTensorUnits D R →*
    (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.map (L.unitMonoidMatrix D R)

/-- First inverse-array equation, with no receiving flatness premise. -/
theorem stableTensorUnits_matrix_inverse_left (g : L.stableTensorUnits D R) :
    (1+L.stableTensorMatrix D R g.val.val.snd)*
      (1+L.stableTensorMatrix D R (g⁻¹).val.val.snd)=1 := by
  have h := (L.stableTensorUnitMatrix D R g).val_inv
  change (L.unitMonoidMatrix D R g.val)*(L.unitMonoidMatrix D R g.inv)=1 at h
  rw [Units.inv_eq_val_inv g] at h
  simpa only [L.unitMonoidMatrix_coordinates D R] using h

/-- Second inverse-array equation, with the same inverse. -/
theorem stableTensorUnits_matrix_inverse_right (g : L.stableTensorUnits D R) :
    (1+L.stableTensorMatrix D R (g⁻¹).val.val.snd)*
      (1+L.stableTensorMatrix D R g.val.val.snd)=1 := by
  have h := (L.stableTensorUnitMatrix D R g).inv_val
  change (L.unitMonoidMatrix D R g.inv)*(L.unitMonoidMatrix D R g.val)=1 at h
  rw [Units.inv_eq_val_inv g] at h
  simpa only [L.unitMonoidMatrix_coordinates D R] using h
end LocalDensityMass.BasedLattice
