import LocalDensityMass.Foundations.GroupSchemes.UnitDerivative
import LocalDensityMass.Foundations.FlatDescent.UnitScalarNaturality
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Whole Htilde conjugation and rho cocycle on every receiving ring.
The proof-only polynomial receiver is free. No flatness is assumed on the final receiver. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]
local instance conjugationEndAddGroup : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance conjugationFormsAddGroup : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

/-- The same integral h-adjoint Gram equation on every receiving tensor, without cancellation. -/
theorem stableTensorAdjoint_gram (X : R ⊗[A] L.stableEnd D) :
    L.gram.map (algebraMap A R) * L.stableTensorMatrix D R (L.stableTensorAdjoint D R X) =
      (L.stableTensorMatrix D R X).transpose * L.gram.map (algebraMap A R) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,Matrix.transpose_zero,Matrix.mul_zero,Matrix.zero_mul]
  | add X Y hx hy => simp only [map_add,Matrix.mul_add,Matrix.transpose_add,Matrix.add_mul,hx,hy]
  | tmul r X =>
    rw [L.stableTensorAdjoint_tmul D R,L.stableTensorMatrix_tmul D R,
      L.stableTensorMatrix_tmul D R]
    simp only [Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_mul]
    let φ := algebraMap A R
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map φ)
      (L.initialAdjoint_gram X.val)
    have hmul (M N : Matrix (Fin n) (Fin n) A) : (M*N).map φ=M.map φ*N.map φ := by
      simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_mul M N
    rw [hmul,hmul] at h
    exact congrArg (fun M : Matrix (Fin n) (Fin n) R => r • M) h

/-- (1+adjoint(Y))*Z*(1+Y) inside the same non-unital T tensor. No identity is put in T. -/
def stableTensorConjugation (Y : R ⊗[A] L.stableEnd D) :
    Module.End R (R ⊗[A] L.stableEnd D) :=
  (L.stableTensorAdjointAction D R Y).comp (LinearMap.id+LinearMap.mulRight R Y)

@[simp]
theorem stableTensorConjugation_apply (Y Z : R ⊗[A] L.stableEnd D) :
    L.stableTensorConjugation D R Y Z =
      (Z+Z*Y)+L.stableTensorAdjoint D R Y*(Z+Z*Y) := rfl

theorem stableTensorConjugation_matrix (Y Z : R ⊗[A] L.stableEnd D) :
    L.stableTensorMatrix D R (L.stableTensorConjugation D R Y Z) =
      (1+L.stableTensorMatrix D R (L.stableTensorAdjoint D R Y)) *
        L.stableTensorMatrix D R Z * (1+L.stableTensorMatrix D R Y) := by
  rw [L.stableTensorConjugation_apply D R]
  simp only [map_add,L.stableTensorMatrix_mul D R]
  noncomm_ring

/-- Lift through the same Psi section,conjugate in T, then apply whole Psi.
A group-action/cocycle law is a separate obligation. -/
def stableFormsConjugation (Y : R ⊗[A] L.stableEnd D) :
    Module.End R (R ⊗[A] L.stableForms D) :=
  (L.stableTensorPsi D R).comp
    ((L.stableTensorConjugation D R Y).comp (L.stableTensorPsiSection D R))

/-- Entire matrix triangle for the Htilde map. This does not invert its matrix inclusion. -/
theorem stableFormsConjugation_matrix (Y : R ⊗[A] L.stableEnd D)
    (C : R ⊗[A] L.stableForms D) :
    L.stableFormsTensorMatrix D R (L.stableFormsConjugation D R Y C) =
      (1+L.stableTensorMatrix D R Y).transpose * L.stableFormsTensorMatrix D R C *
        (1+L.stableTensorMatrix D R Y) := by
  let Z := L.stableTensorPsiSection D R C
  let δ := L.gram.map (algebraMap A R)
  let J := 1+L.stableTensorMatrix D R Y
  let K := 1+L.stableTensorMatrix D R (L.stableTensorAdjoint D R Y)
  have hΨ : L.stableTensorPsi D R Z=C :=
    congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
      (L.stableTensorPsi_section D R)
  have hA : δ*K=J.transpose*δ := by
    dsimp only [δ,K,J]
    simp only [Matrix.mul_add,Matrix.mul_one,Matrix.transpose_add,Matrix.transpose_one,
      Matrix.add_mul,Matrix.one_mul]
    rw [L.stableTensorAdjoint_gram D R Y]
  have hB : K.transpose*δ=δ*J := by
    have hh := L.stableTensorAdjoint_gram D R (L.stableTensorAdjoint D R Y)
    rw [L.stableTensorAdjoint_involutive D R Y] at hh
    dsimp only [δ,K,J]
    simp only [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one]
    rw [←hh]
  change L.stableFormsTensorMatrix D R
    (L.stableTensorPsi D R (L.stableTensorConjugation D R Y Z))=_
  rw [L.stableTensorPsi_matrix D R,L.stableTensorConjugation_matrix D R]
  change δ*(K*L.stableTensorMatrix D R Z*J)+
    (K*L.stableTensorMatrix D R Z*J).transpose*δ=J.transpose*L.stableFormsTensorMatrix D R C*J
  calc
    _ = (δ*K)*L.stableTensorMatrix D R Z*J+
      J.transpose*(L.stableTensorMatrix D R Z).transpose*(K.transpose*δ) := by
        simp only [Matrix.transpose_mul]
        noncomm_ring
    _ = J.transpose*(δ*L.stableTensorMatrix D R Z+
      (L.stableTensorMatrix D R Z).transpose*δ)*J := by rw [hA,hB]; noncomm_ring
    _ = _ := by rw [←L.stableTensorPsi_matrix D R Z,hΨ]

variable {R} {S : Type u} [CommRing S] [Algebra A S]

theorem stableTensorConjugation_natural (f : R →ₐ[A] S)
    (Y Z : R ⊗[A] L.stableEnd D) :
    ScalarExtension.map f (L.stableTensorConjugation D R Y Z) =
      L.stableTensorConjugation D S (ScalarExtension.map f Y) (ScalarExtension.map f Z) := by
  have ha := L.stableTensorAdjoint_natural D R f Y
  change ScalarExtension.map f (L.stableTensorAdjoint D R Y)=
    L.stableTensorAdjoint D S (ScalarExtension.map f Y) at ha
  simp only [L.stableTensorConjugation_apply D R,L.stableTensorConjugation_apply D S,
    map_add,L.stableTensor_mul_natural D f,ha]

theorem stableFormsConjugation_natural (f : R →ₐ[A] S)
    (Y : R ⊗[A] L.stableEnd D) (C : R ⊗[A] L.stableForms D) :
    ScalarExtension.map f (L.stableFormsConjugation D R Y C) =
      L.stableFormsConjugation D S (ScalarExtension.map f Y) (ScalarExtension.map f C) := by
  change ScalarExtension.map f (L.stableTensorPsi D R
    (L.stableTensorConjugation D R Y (L.stableTensorPsiSection D R C)))=_
  rw [L.stableTensorPsi_natural D R f,L.stableTensorConjugation_natural D f,
    L.stableTensorPsiSection_natural D R f]
  rfl

/-- Identity conjugation on the entire Htilde tensor. -/
theorem stableFormsConjugation_zero
    (C : R ⊗[A] L.stableForms D) :
    L.stableFormsConjugation D R 0 C=C := by
  change L.stableTensorPsi D R
    ((L.stableTensorPsiSection D R C+L.stableTensorPsiSection D R C*0)+
      L.stableTensorAdjoint D R 0*
        (L.stableTensorPsiSection D R C+L.stableTensorPsiSection D R C*0))=C
  simpa only [mul_zero,map_zero,zero_mul,add_zero,LinearMap.comp_apply,LinearMap.id_apply] using
    congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
      (L.stableTensorPsi_section D R)

private abbrev choConjugationParameterRing :=
  MvPolynomial ((Bool × Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) ⊕
    Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) A

/-- Basis coordinates specialize three universal tensors to the given tensors.
The ring is free over A internally. This is not a section of the receiving coefficient map. -/
private theorem choConjugationPolynomialLift
    (X Y : R ⊗[A] L.stableEnd D) (C : R ⊗[A] L.stableForms D) :
    ∃ (f : choConjugationParameterRing (A:=A) (n:=n) →ₐ[A] R)
      (x y : choConjugationParameterRing (A:=A) (n:=n) ⊗[A] L.stableEnd D)
      (c : choConjugationParameterRing (A:=A) (n:=n) ⊗[A] L.stableForms D),
      ScalarExtension.map f x=X ∧ ScalarExtension.map f y=Y ∧ ScalarExtension.map f c=C := by
  let P := choConjugationParameterRing (A:=A) (n:=n)
  let vals : ((Bool × Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) ⊕
      Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) → R :=
    fun j => match j with
    | .inl (b,i) => if b then (L.stableTensorBasis D R).repr Y i
      else (L.stableTensorBasis D R).repr X i
    | .inr j => (L.stableFormsTensorBasis D R).repr C j
  let f : P →ₐ[A] R := MvPolynomial.aeval vals
  let t (b : Bool) : P ⊗[A] L.stableEnd D :=
    (L.stableTensorBasis D P).equivFun.symm (fun i => MvPolynomial.X (.inl (b,i)))
  let c : P ⊗[A] L.stableForms D :=
    (L.stableFormsTensorBasis D P).equivFun.symm (fun j => MvPolynomial.X (.inr j))
  have ht (b : Bool) : ScalarExtension.map f (t b)=(if b then Y else X) := by
    apply (L.stableTensorBasis D R).repr.injective
    ext i
    change (L.stableTensorBasis D R).repr
      (TensorProduct.map f.toLinearMap LinearMap.id (t b)) i=_
    rw [←L.stableTensorBasis_natural D P f]
    have hb := congrFun ((L.stableTensorBasis D P).equivFun.apply_symm_apply
      (fun i => MvPolynomial.X (.inl (b,i)))) i
    change (L.stableTensorBasis D P).repr (t b) i=MvPolynomial.X (.inl (b,i)) at hb
    rw [hb]
    change MvPolynomial.aeval vals (MvPolynomial.X (.inl (b,i)))=_
    rw [MvPolynomial.aeval_X]
    cases b <;> rfl
  refine ⟨f,t false,t true,c,ht false,ht true,?_⟩
  apply (L.stableFormsTensorBasis D R).repr.injective
  ext j
  change (L.stableFormsTensorBasis D R).repr
    (TensorProduct.map f.toLinearMap LinearMap.id c) j=_
  rw [←L.stableFormsTensorBasis_natural D P f]
  have hb := congrFun ((L.stableFormsTensorBasis D P).equivFun.apply_symm_apply
    (fun j => MvPolynomial.X (.inr j))) j
  change (L.stableFormsTensorBasis D P).repr c j=MvPolynomial.X (.inr j) at hb
  rw [hb]
  exact MvPolynomial.aeval_X vals (.inr j)

/-- Whole rho cocycle, including nonflat and nonreduced receivers. -/
theorem stableTensorRhoDifference_cocycle
    (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorRhoDifference D R (X+Y+X*Y)=
      L.stableTensorRhoDifference D R Y+
        L.stableFormsConjugation D R Y (L.stableTensorRhoDifference D R X) := by
  let P := choConjugationParameterRing (A:=A) (n:=n)
  obtain ⟨f,x,y,c,hx,hy,hc⟩ := choConjugationPolynomialLift L D X Y
    (0 : R ⊗[A] L.stableForms D)
  have h : L.stableTensorRhoDifference D P (x+y+x*y)=
      L.stableTensorRhoDifference D P y+
        L.stableFormsConjugation D P y (L.stableTensorRhoDifference D P x) := by
    have hmatrix (δ J K : Matrix (Fin n) (Fin n) P) :
        (J*K).transpose*δ*(J*K)-δ=
          (K.transpose*δ*K-δ)+K.transpose*(J.transpose*δ*J-δ)*K := by
      rw [Matrix.transpose_mul]
      simp only [mul_sub,sub_mul,mul_assoc]
      abel
    have hm : (1 : Matrix (Fin n) (Fin n) P)+
        L.stableTensorMatrix D P (x+y+x*y)=
          (1+L.stableTensorMatrix D P x)*(1+L.stableTensorMatrix D P y) := by
      simp only [map_add,L.stableTensorMatrix_mul D P]
      noncomm_ring
    apply L.stableFormsTensorMatrix_injective D P
    rw [L.stableTensorRhoDifference_matrix D P (x+y+x*y),
      map_add (L.stableFormsTensorMatrix D P)
        (L.stableTensorRhoDifference D P y)
        (L.stableFormsConjugation D P y (L.stableTensorRhoDifference D P x)),
      L.stableFormsConjugation_matrix D P y (L.stableTensorRhoDifference D P x),
      L.stableTensorRhoDifference_matrix D P y,L.stableTensorRhoDifference_matrix D P x]
    simp only [hm]
    exact hmatrix (L.gram.map (algebraMap A P))
      (1+L.stableTensorMatrix D P x) (1+L.stableTensorMatrix D P y)
  have hp : ScalarExtension.map f (x+y+x*y)=X+Y+X*Y := by
    simp only [map_add,L.stableTensor_mul_natural D f,hx,hy]
  have hprod := L.stableTensorRhoDifference_natural D P f (x+y+x*y)
  rw [hp] at hprod
  have hX := L.stableTensorRhoDifference_natural D P f x
  rw [hx] at hX
  have hY := L.stableTensorRhoDifference_natural D P f y
  rw [hy] at hY
  have hact := L.stableFormsConjugation_natural D f y
    (L.stableTensorRhoDifference D P x)
  rw [hy,hX] at hact
  exact hprod.symm.trans ((congrArg (ScalarExtension.map f) h).trans
    ((map_add (ScalarExtension.map f) _ _).trans
      (congrArg₂ (fun C E : R ⊗[A] L.stableForms D => C+E) hY hact)))

/-- Conjugation reverses the same formal monoid product, on the entire Htilde tensor. -/
theorem stableFormsConjugation_comp
    (X Y : R ⊗[A] L.stableEnd D) (C : R ⊗[A] L.stableForms D) :
    L.stableFormsConjugation D R Y (L.stableFormsConjugation D R X C)=
      L.stableFormsConjugation D R (X+Y+X*Y) C := by
  let P := choConjugationParameterRing (A:=A) (n:=n)
  obtain ⟨f,x,y,c,hx,hy,hc⟩ := choConjugationPolynomialLift L D X Y C
  have h : L.stableFormsConjugation D P y (L.stableFormsConjugation D P x c)=
      L.stableFormsConjugation D P (x+y+x*y) c := by
    apply L.stableFormsTensorMatrix_injective D P
    simp only [L.stableFormsConjugation_matrix D P,map_add,
      L.stableTensorMatrix_mul D P,Matrix.transpose_add,Matrix.transpose_mul,
      Matrix.transpose_one]
    noncomm_ring
  have hp : ScalarExtension.map f (x+y+x*y)=X+Y+X*Y := by
    simp only [map_add,L.stableTensor_mul_natural D f,hx,hy]
  have hinner := L.stableFormsConjugation_natural D f x c
  have houter := L.stableFormsConjugation_natural D f y
    (L.stableFormsConjugation D P x c)
  rw [hy,hinner,hx,hc] at houter
  have hprod := L.stableFormsConjugation_natural D f (x+y+x*y) c
  rw [hp,hc] at hprod
  exact houter.symm.trans ((congrArg (ScalarExtension.map f) h).trans hprod)

/-- Both whole action inverses use the stored unit inverse, before matrix inclusion. -/
theorem stableFormsConjugation_comp_inverse
    (g : L.stableTensorUnits D R) :
    (L.stableFormsConjugation D R g.val.val.snd).comp
      (L.stableFormsConjugation D R (g⁻¹).val.val.snd)=LinearMap.id ∧
    (L.stableFormsConjugation D R (g⁻¹).val.val.snd).comp
      (L.stableFormsConjugation D R g.val.val.snd)=LinearMap.id := by
  obtain ⟨hXY,hYX⟩ := L.stableTensorUnits_inverse_coordinates D R g
  constructor
  · apply LinearMap.ext
    intro C
    change L.stableFormsConjugation D R g.val.val.snd
      (L.stableFormsConjugation D R (g⁻¹).val.val.snd C)=C
    rw [L.stableFormsConjugation_comp D,hYX,L.stableFormsConjugation_zero D]
  · apply LinearMap.ext
    intro C
    change L.stableFormsConjugation D R (g⁻¹).val.val.snd
      (L.stableFormsConjugation D R g.val.val.snd C)=C
    rw [L.stableFormsConjugation_comp D,hXY,L.stableFormsConjugation_zero D]

/-- Automorphism of the entire Htilde tensor at every formal unit. -/
def stableFormsUnitConjugation
    (g : L.stableTensorUnits D R) :
    (R ⊗[A] L.stableForms D) ≃ₗ[R] R ⊗[A] L.stableForms D :=
  { L.stableFormsConjugation D R g.val.val.snd with
    invFun := L.stableFormsConjugation D R (g⁻¹).val.val.snd
    left_inv := fun C => congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
      (L.stableFormsConjugation_comp_inverse D g).2
    right_inv := fun C => congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
      (L.stableFormsConjugation_comp_inverse D g).1 }
end LocalDensityMass.BasedLattice
