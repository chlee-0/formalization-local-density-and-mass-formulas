import LocalDensityMass.Foundations.GroupSchemes.InitialForms
import Mathlib.LinearAlgebra.Quotient.Defs

/-! The additive quotient map and conjugation witness in Cho3.4.3/3.9.
The quotient is by the image of the same A-linear psi;phiBar is not A-linear. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

section GenericChoCoker
variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
  (phi : M → N) (psi : M →ₗ[A] N) (cross : M → M → M)
  (hzero : phi 0=0)
  (hadd : ∀ X Y, phi (X+Y)=phi X+phi Y+psi (cross X Y))

-- The quotient constructor is elaborated without concrete matrix data.
private def choGenericPhiBar : M →+ N ⧸ LinearMap.range psi where
  toFun X := Submodule.Quotient.mk (p:=LinearMap.range psi) (phi X)
  map_zero' := (congrArg (fun Y : N =>
    Submodule.Quotient.mk (p:=LinearMap.range psi) Y) hzero).trans
      (Submodule.Quotient.mk_zero _)
  map_add' X Y := by
    have hc : (Submodule.Quotient.mk (psi (cross X Y)) : N ⧸ LinearMap.range psi)=0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨cross X Y,rfl⟩
    change (Submodule.Quotient.mk (phi (X+Y)) : N ⧸ LinearMap.range psi)=_
    rw [hadd,Submodule.Quotient.mk_add,Submodule.Quotient.mk_add,hc,add_zero]

private theorem choGenericPhiBar_zero_iff (X : M) :
    choGenericPhiBar phi psi cross hzero hadd X=0 ↔ ∃ Z, psi Z=phi X := by
  exact Submodule.Quotient.mk_eq_zero _

private theorem choGenericPhiBar_smul
    (hsmul : ∀ (a : A) (X : M), phi (a • X)=(a*a) • phi X) (a : A) (X : M) :
    choGenericPhiBar phi psi cross hzero hadd (a • X)=
      (a*a) • choGenericPhiBar phi psi cross hzero hadd X := by
  change (Submodule.Quotient.mk (phi (a • X)) : N ⧸ LinearMap.range psi)=
    (a*a) • (Submodule.Quotient.mk (phi X) : N ⧸ LinearMap.range psi)
  rw [hsmul,Submodule.Quotient.mk_smul]
end GenericChoCoker

private theorem choPhi_zero : L.initialPhi 0=0 := by
  simpa only [zero_smul,zero_mul] using L.initialPhi_smul (0:A) 0

/-- Same phi followed by the quotient by the entire psi image. -/
def initialPhiBar :=
  choGenericPhiBar (A:=A) (M:=↥L.initialEnd) (N:=↥L.initialForms)
    L.initialPhi L.initialPsi (fun X Y => L.initialAdjoint X*Y)
    (choPhi_zero L) L.initialPhi_add

/-- Exact kernel criterion supplies an psi preimage. -/
theorem initialPhiBar_eq_zero_iff (X : L.initialEnd) :
    L.initialPhiBar X=0 ↔
      ∃ Z : L.initialEnd, L.initialPsi Z=L.initialPhi X := by
  simpa only [initialPhiBar] using
    (choGenericPhiBar_zero_iff (A:=A) L.initialPhi L.initialPsi
      (fun X Y => L.initialAdjoint X*Y) (choPhi_zero L) L.initialPhi_add X)

/-- The scalar action remains quadratic after the additive quotient. -/
theorem initialPhiBar_smul (a : A) (X : L.initialEnd) :
    L.initialPhiBar (a • X)=(a*a) • L.initialPhiBar X := by
  simpa only [initialPhiBar] using
    (choGenericPhiBar_smul (A:=A) L.initialPhi L.initialPsi
      (fun X Y => L.initialAdjoint X*Y) (choPhi_zero L) L.initialPhi_add
      L.initialPhi_smul a X)

/-- Cho3.9 uses the conjugation witness, not a caller image certificate. -/
theorem initialPhi_mul_witness (X Y Z : L.initialEnd)
    (hZ : L.initialPhi X=L.initialPsi Z) :
    L.initialPhi (X*Y)=
      L.initialPsi (L.initialAdjoint Y*Z*Y) := by
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (fun C : L.initialForms => C.val.val) hZ
  change X.val.transpose*L.gram*X.val=L.gram*Z.val+Z.val.transpose*L.gram at he
  have hy := L.initialAdjoint_gram Y
  have hyt : (L.initialAdjoint Y).val.transpose*L.gram=L.gram*Y.val := by
    have ht := congrArg Matrix.transpose hy
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,L.gram_symmetric.eq] using ht
  have hleft : L.gram*((L.initialAdjoint Y).val*Z.val*Y.val)=
      Y.val.transpose*L.gram*Z.val*Y.val := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hy]
  have hright : ((L.initialAdjoint Y).val*Z.val*Y.val).transpose*L.gram=
      Y.val.transpose*Z.val.transpose*L.gram*Y.val := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [hyt]
  change (X.val*Y.val).transpose*L.gram*(X.val*Y.val)=
    L.gram*((L.initialAdjoint Y).val*Z.val*Y.val)+
      ((L.initialAdjoint Y).val*Z.val*Y.val).transpose*L.gram
  rw [hleft,hright]
  calc
    _=Y.val.transpose*(X.val.transpose*L.gram*X.val)*Y.val := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _=Y.val.transpose*(L.gram*Z.val+Z.val.transpose*L.gram)*Y.val := by rw [he]
    _=_ := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
end LocalDensityMass.BasedLattice
