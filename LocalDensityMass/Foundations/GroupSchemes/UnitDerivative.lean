import LocalDensityMass.Foundations.AffineGeometry.Morphisms.WholeRhoFibre

/-! The unit action splits the whole rho derivative on every receiver. -/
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
local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Both equations of the same stored inverse, before any receiving matrix map. -/
theorem stableTensorUnits_inverse_coordinates (g : L.stableTensorUnits D R) :
    g.val.val.snd+(g⁻¹).val.val.snd+g.val.val.snd*(g⁻¹).val.val.snd=0 ∧
    (g⁻¹).val.val.snd+g.val.val.snd+(g⁻¹).val.val.snd*g.val.val.snd=0 := by
  have h (u : L.stableTensorUnits D R) :
      u.val.val.snd+(u⁻¹).val.val.snd+u.val.val.snd*(u⁻¹).val.val.snd=0 := by
    have hu : L.unitMonoidPoint D R u.val.val.snd=u.val :=
      (L.unitMonoidPointEquiv D R).apply_symm_apply u.val
    have hi : L.unitMonoidPoint D R (u⁻¹).val.val.snd=(u⁻¹).val :=
      (L.unitMonoidPointEquiv D R).apply_symm_apply (u⁻¹).val
    apply (L.unitMonoidPointEquiv D R).injective
    change L.unitMonoidPoint D R
      (u.val.val.snd+(u⁻¹).val.val.snd+u.val.val.snd*(u⁻¹).val.val.snd)=
        L.unitMonoidPoint D R 0
    calc
      _=L.unitMonoidPoint D R u.val.val.snd*
          L.unitMonoidPoint D R (u⁻¹).val.val.snd :=
        (L.unitMonoidPoint_mul D R _ _).symm
      _=u.val*(u⁻¹).val := by rw [hu,hi]
      _=1 := by simpa only [Units.inv_eq_val_inv] using u.val_inv
      _=L.unitMonoidPoint D R 0 := rfl
  exact ⟨h g,by simpa only [inv_inv] using h (g⁻¹)⟩

/-- Left action of the same formal adjoint unit 1+adjoint(X) on Ttilde. -/
def stableTensorAdjointAction (X : R ⊗[A] L.stableEnd D) :
    (R ⊗[A] L.stableEnd D) →ₗ[R] R ⊗[A] L.stableEnd D :=
  LinearMap.id+LinearMap.mulLeft R (L.stableTensorAdjoint D R X)

/-- Exact whole-module action, with no identity placed inside Ttilde. -/
theorem stableTensorAdjointAction_apply (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorAdjointAction D R X Y=
      Y+L.stableTensorAdjoint D R X*Y := rfl

/-- Both inverse action equations follow from the unit and adjoint anti-multiplication. -/
theorem stableTensorAdjointAction_comp_inverse (g : L.stableTensorUnits D R) :
    (L.stableTensorAdjointAction D R g.val.val.snd).comp
      (L.stableTensorAdjointAction D R (g⁻¹).val.val.snd)=LinearMap.id ∧
    (L.stableTensorAdjointAction D R (g⁻¹).val.val.snd).comp
      (L.stableTensorAdjointAction D R g.val.val.snd)=LinearMap.id := by
  obtain ⟨hXY,hYX⟩ := L.stableTensorUnits_inverse_coordinates D R g
  have haXY := congrArg (L.stableTensorAdjoint D R) hXY
  have haYX := congrArg (L.stableTensorAdjoint D R) hYX
  simp only [map_add,L.stableTensorAdjoint_mul D R,map_zero] at haXY haYX
  have cancel (U V : R ⊗[A] L.stableEnd D) (h : V+U+U*V=0)
      (Z : R ⊗[A] L.stableEnd D) : (Z+V*Z)+U*(Z+V*Z)=Z := by
    have hh := congrArg (fun W => W*Z) h
    simp only [add_mul,mul_assoc,zero_mul] at hh
    rw [mul_add]
    calc
      Z+V*Z+(U*Z+U*(V*Z))=Z+(V*Z+U*Z+U*(V*Z)) := by abel
      _=Z := by rw [hh,add_zero]
  constructor
  · apply LinearMap.ext
    intro Z
    exact cancel _ _ haYX Z
  · apply LinearMap.ext
    intro Z
    exact cancel _ _ haXY Z

/-- Internally defined right inverse of the whole rho derivative at each formal unit. -/
def stableTensorRhoDerivativeSection (g : L.stableTensorUnits D R) :
    (R ⊗[A] L.stableForms D) →ₗ[R] R ⊗[A] L.stableEnd D :=
  (L.stableTensorAdjointAction D R (g⁻¹).val.val.snd).comp
    (L.stableTensorPsiSection D R)

/-- Whole derivative splitting over every receiving ring. No receiving flatness or caller section. -/
theorem stableTensorRhoDerivative_section (g : L.stableTensorUnits D R) :
    (L.stableTensorRhoDerivative D R g.val.val.snd).comp
      (L.stableTensorRhoDerivativeSection D R g)=LinearMap.id := by
  apply LinearMap.ext
  intro C
  have h := congrArg
    (fun f : Module.End R (R ⊗[A] L.stableEnd D) =>
      f (L.stableTensorPsiSection D R C))
      (L.stableTensorAdjointAction_comp_inverse D R g).1
  change L.stableTensorPsi D R
    (L.stableTensorAdjointAction D R g.val.val.snd
      (L.stableTensorAdjointAction D R (g⁻¹).val.val.snd
        (L.stableTensorPsiSection D R C)))=C
  rw [show L.stableTensorAdjointAction D R g.val.val.snd
      (L.stableTensorAdjointAction D R (g⁻¹).val.val.snd
        (L.stableTensorPsiSection D R C))=
      L.stableTensorPsiSection D R C from h]
  exact congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
    (L.stableTensorPsi_section D R)

/-- Reduction to zero is detected by every tensor-basis coefficient. -/
theorem stableTensorBasis_mem_ideal (I : Ideal R)
    (X : R ⊗[A] L.stableEnd D)
    (hX : ScalarExtension.map (Ideal.Quotient.mkₐ A I) X=0)
    (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    (L.stableTensorBasis D R).repr X j ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := L.stableTensorBasis_natural D R (Ideal.Quotient.mkₐ A I) X j
  simpa only [ScalarExtension.map,LinearMap.rTensor_def,Ideal.Quotient.mkₐ_eq_mk] using
    (h.trans (by
      simpa only [ScalarExtension.map,LinearMap.rTensor_def,map_zero,Finsupp.zero_apply] using
        congrArg (fun Y => (L.stableTensorBasis D (R ⧸ I)).repr Y j) hX))

/-- The same integral quadratic remainder vanishes on a square-zero kernel. -/
theorem stableTensorPhi_squareZero (I : Ideal R) (hI : I^2=⊥)
    (X : R ⊗[A] L.stableEnd D)
    (hX : ScalarExtension.map (Ideal.Quotient.mkₐ A I) X=0) :
    L.stableTensorPhi D R X=0 := by
  let b := L.stableTensorBasis D R
  let c := fun j => b.repr X j
  let Z := ∑ j, c j • b j
  have hZ : Z=X := b.sum_repr X
  let B := (QuadraticMap.toBilin (L.stablePhiQuadratic D)
    (L.smoothStageBasis (L.stabilizationIndex D))).baseChange R
  have hc (j : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) : c j ∈ I :=
    L.stableTensorBasis_mem_ideal D R I X hX j
  change B X X=0
  calc
    B X X=B Z Z := by rw [hZ]
    _=0 := by
      dsimp only [Z]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [smul_smul]
      have hmem : c i*c j ∈ I*I := Ideal.mul_mem_mul (hc i) (hc j)
      rw [← pow_two,hI] at hmem
      rw [Ideal.mem_bot.mp hmem,zero_smul]

/-- The internally constructed derivative section preserves every quotient-zero kernel. -/
theorem stableTensorRhoDerivativeSection_quotient_zero
    (I : Ideal R) (g : L.stableTensorUnits D R)
    (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    ScalarExtension.map (Ideal.Quotient.mkₐ A I)
      (L.stableTensorRhoDerivativeSection D R g C)=0 := by
  have hs : ScalarExtension.map (Ideal.Quotient.mkₐ A I)
      (L.stableTensorPsiSection D R C)=0 :=
    (L.stableTensorPsiSection_natural D R (Ideal.Quotient.mkₐ A I) C).trans
      (by rw [hC,map_zero])
  change ScalarExtension.map (Ideal.Quotient.mkₐ A I)
    (L.stableTensorPsiSection D R C+
      L.stableTensorAdjoint D R (g⁻¹).val.val.snd*
        L.stableTensorPsiSection D R C)=0
  simp only [map_add,L.stableTensor_mul_natural D (Ideal.Quotient.mkₐ A I),
    hs,mul_zero,add_zero]

/-- Exact whole-rho correction across a square-zero ideal, without changing target modules. -/
theorem stableTensorRhoDifference_correct_squareZero
    (I : Ideal R) (hI : I^2=⊥) (g : L.stableTensorUnits D R)
    (C : R ⊗[A] L.stableForms D)
    (hC : ScalarExtension.map (Ideal.Quotient.mkₐ A I) C=0) :
    L.stableTensorRhoDifference D R
      (g.val.val.snd-L.stableTensorRhoDerivativeSection D R g C)=
      L.stableTensorRhoDifference D R g.val.val.snd-C := by
  let Z := L.stableTensorRhoDerivativeSection D R g C
  have hZ : ScalarExtension.map (Ideal.Quotient.mkₐ A I) Z=0 :=
    L.stableTensorRhoDerivativeSection_quotient_zero D R I g C hC
  have hphi : L.stableTensorPhi D R Z=0 :=
    L.stableTensorPhi_squareZero D R I hI Z hZ
  have hderiv : L.stableTensorRhoDerivative D R g.val.val.snd Z=C :=
    congrArg (fun f : Module.End R (R ⊗[A] L.stableForms D) => f C)
      (L.stableTensorRhoDerivative_section D R g)
  have h := L.stableTensorRhoDifference_add D R g.val.val.snd (-Z)
  simpa only [sub_eq_add_neg,map_neg,QuadraticMap.map_neg,hphi,hderiv,add_zero] using h
end LocalDensityMass.BasedLattice
