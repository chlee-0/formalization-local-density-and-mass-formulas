import LocalDensityMass.Foundations.AffineGeometry.Coordinates.UnitRhoCoordinates
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The entire ideal of the Htilde-valued rho-minus-h fibre. -/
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

/-- Choose psi preimages only for the Htilde A-basis, then extend linearly. -/
def stablePsiSection : L.stableForms D →ₗ[A] L.stableEnd D :=
  (L.stableFormsBasis D).constr A (fun j =>
    Classical.choose (L.stablePsi_surjective D (L.stableFormsBasis D j)))

/-- This is an splitting of same psi, not a caller certificate. -/
theorem stablePsi_section :
    (L.stablePsi D).comp (L.stablePsiSection D)=LinearMap.id := by
  apply (L.stableFormsBasis D).ext
  intro j
  change L.stablePsi D
    ((L.stableFormsBasis D).constr A (fun i =>
      Classical.choose (L.stablePsi_surjective D (L.stableFormsBasis D i)))
        (L.stableFormsBasis D j))=L.stableFormsBasis D j
  rw [Module.Basis.constr_basis]
  exact Classical.choose_spec
    (L.stablePsi_surjective D (L.stableFormsBasis D j))

/-- Base change of the fixed A-linear section to every receiver. -/
def stableTensorPsiSection :
    R ⊗[A] L.stableForms D →ₗ[R] R ⊗[A] L.stableEnd D :=
  (L.stablePsiSection D).baseChange R

/-- The same splitting identity holds without receiving flatness. -/
theorem stableTensorPsi_section :
    (L.stableTensorPsi D R).comp (L.stableTensorPsiSection D R)=LinearMap.id := by
  rw [stableTensorPsi,stableTensorPsiSection,
    ←LinearMap.baseChange_comp,L.stablePsi_section D,LinearMap.baseChange_id]

/-- Exact pure tensor formula of the same section, with A-scalar structure. -/
theorem stableTensorPsiSection_tmul (r : R) (C : L.stableForms D) :
    L.stableTensorPsiSection D R (r ⊗ₜ[A] C)=r ⊗ₜ[A] L.stablePsiSection D C := rfl

/-- The fixed section commutes with every receiving A-algebra map. -/
theorem stableTensorPsiSection_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (C : R ⊗[A] L.stableForms D) :
    ScalarExtension.map f (L.stableTensorPsiSection D R C)=
      L.stableTensorPsiSection D S (ScalarExtension.map f C) := by
  induction C using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add C E hC hE => simp only [map_add,hC,hE]
  | tmul r C =>
    simp only [L.stableTensorPsiSection_tmul D R,ScalarExtension.map_tmul,
      L.stableTensorPsiSection_tmul D S]
/-- The derivative at 1+X, in the whole Htilde coordinate module. -/
def stableTensorRhoDerivative (X : R ⊗[A] L.stableEnd D) :
    (R ⊗[A] L.stableEnd D) →ₗ[R] R ⊗[A] L.stableForms D :=
  (L.stableTensorPsi D R).comp
    (LinearMap.id + LinearMap.mulLeft R (L.stableTensorAdjoint D R X))

/-- Exact quadratic remainder before any square-zero specialization. -/
theorem stableTensorRhoDifference_add
    (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorRhoDifference D R (X+Y) =
      L.stableTensorRhoDifference D R X +
        L.stableTensorRhoDerivative D R X Y + L.stableTensorPhi D R Y := by
  simp only [stableTensorRhoDifference,stableTensorRhoDerivative,
    LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.mulLeft_apply,
    map_add,L.stableTensorPhi_add D R]
  abel

/-- Every Htilde equation is retained, without taking a radical. -/
def wholeRhoIdeal : Ideal (L.unitOpenRing D) :=
  Ideal.span (Set.range (fun j => L.unitRhoCoordinateMap D (MvPolynomial.X j)))

/-- Coordinate ring of the whole zero fibre. -/
abbrev wholeRhoFibreRing :=
  L.unitOpenRing D ⧸ L.wholeRhoIdeal D

/-- The whole ideal vanishes precisely when the entire Htilde value vanishes. -/
theorem wholeRhoIdeal_le_ker_iff (f : L.unitOpenRing D →ₐ[A] R) :
    L.wholeRhoIdeal D ≤ RingHom.ker f.toRingHom ↔
    L.stableTensorRhoDifference D R
      (L.unitOpenPointEquiv D R f).val.val.snd = 0 := by
  change Ideal.span _ ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h
    apply (L.stableFormsTensorBasis D R).repr.injective
    ext j
    have hj := h (Set.mem_range_self j)
    change f (L.unitRhoCoordinateMap D (MvPolynomial.X j)) = 0 at hj
    rw [L.unitRhoCoordinateMap_point D R] at hj
    simpa only [unitRhoCoordinates, map_zero, Finsupp.zero_apply] using hj
  · intro h x hx
    obtain ⟨j, rfl⟩ := hx
    change f (L.unitRhoCoordinateMap D (MvPolynomial.X j)) = 0
    rw [L.unitRhoCoordinateMap_point D R]
    simp only [unitRhoCoordinates,h,map_zero,Finsupp.zero_apply]

/-- Both directions use the unit-open dictionary and the entire quotient ideal. -/
def wholeRhoFibrePointEquiv :
    (L.wholeRhoFibreRing D →ₐ[A] R) ≃
    {g : (L.unitMonoid D R)ˣ |
      L.stableTensorRhoDifference D R g.val.val.snd = 0} := by
  let I : Ideal (L.unitOpenRing D) := L.wholeRhoIdeal D
  let e := L.unitOpenPointEquiv D R
  let q := Ideal.Quotient.mkₐ A I
  have vanishing (f : L.unitOpenRing D →ₐ[A] R) :
      I ≤ RingHom.ker f.toRingHom ↔
      L.stableTensorRhoDifference D R (e f).val.val.snd = 0 :=
    L.wholeRhoIdeal_le_ker_iff D R f
  have qzero (x : L.unitOpenRing D) (hx : x ∈ I) : q x=0 := by
    simpa only [q,Ideal.Quotient.mkₐ_eq_mk] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx : Ideal.Quotient.mk I x=0)
  have forward_mem (f : L.wholeRhoFibreRing D →ₐ[A] R) :
      I ≤ RingHom.ker (f.comp q).toRingHom := by
    intro x hx
    apply RingHom.mem_ker.mpr
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.comp_apply] using
      (congrArg f (qzero x hx)).trans (map_zero f)
  have backward_mem (g : {u : L.stableTensorUnits D R |
      L.stableTensorRhoDifference D R u.val.val.snd=0}) :
      ∀ x, x ∈ I → (e.symm g.val) x=0 := by
    have hg : L.stableTensorRhoDifference D R g.val.val.val.snd=0 :=
      Set.mem_ofPred.mp g.property
    have hker : I ≤ RingHom.ker (e.symm g.val).toRingHom :=
      (vanishing (e.symm g.val)).mpr
        ((congrArg (fun u : L.stableTensorUnits D R =>
          L.stableTensorRhoDifference D R u.val.val.snd)
            (e.apply_symm_apply g.val)).trans hg)
    intro x hx
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using
      RingHom.mem_ker.mp (hker hx)
  let forward (f : L.wholeRhoFibreRing D →ₐ[A] R) :
      {u : L.stableTensorUnits D R |
        L.stableTensorRhoDifference D R u.val.val.snd=0} :=
    ⟨e (f.comp q),(vanishing (f.comp q)).mp (forward_mem f)⟩
  let backward (g : {u : L.stableTensorUnits D R |
      L.stableTensorRhoDifference D R u.val.val.snd=0}) :
      L.wholeRhoFibreRing D →ₐ[A] R :=
    Ideal.Quotient.liftₐ I (e.symm g.val) (backward_mem g)
  have backward_comp (g : {u : L.stableTensorUnits D R |
      L.stableTensorRhoDifference D R u.val.val.snd=0}) :
      (backward g).comp q=e.symm g.val :=
    Ideal.Quotient.liftₐ_comp I (e.symm g.val) (backward_mem g)
  refine { toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro f
    apply Ideal.Quotient.algHom_ext A
    exact (backward_comp (forward f)).trans (e.symm_apply_apply (f.comp q))
  · intro g
    apply Subtype.ext
    exact (congrArg e (backward_comp g)).trans (e.apply_symm_apply g.val)

/-- The whole-fibre point map retains the complete formal unit. -/
theorem wholeRhoFibrePointEquiv_val
    (f : L.wholeRhoFibreRing D →ₐ[A] R) :
    (L.wholeRhoFibrePointEquiv D R f).val =
      L.unitOpenPointEquiv D R
        (f.comp (Ideal.Quotient.mkₐ A (L.wholeRhoIdeal D))) := rfl

/-- Every receiving scalar map preserves the whole Htilde zero fibre. -/
def wholeRhoFibreUnitScalarMap {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) :
    {g : (L.unitMonoid D R)ˣ |
      L.stableTensorRhoDifference D R g.val.val.snd = 0} →
    {g : (L.unitMonoid D S)ˣ |
      L.stableTensorRhoDifference D S g.val.val.snd = 0} := fun g =>
  ⟨L.stableTensorUnitScalarMap D f g.val,by
    change L.stableTensorRhoDifference D S
      (ScalarExtension.map f g.val.val.val.snd) = 0
    rw [← L.stableTensorRhoDifference_natural D R f,g.property,map_zero]⟩

/-- The entire quotient point dictionary is natural, with both unit values. -/
theorem wholeRhoFibrePointEquiv_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (g : L.wholeRhoFibreRing D →ₐ[A] R) :
    L.wholeRhoFibrePointEquiv D S (f.comp g) =
      L.wholeRhoFibreUnitScalarMap D R f
        (L.wholeRhoFibrePointEquiv D R g) := by
  apply Subtype.ext
  exact L.unitOpenPointEquiv_natural D f
    (g.comp (Ideal.Quotient.mkₐ A (L.wholeRhoIdeal D)))

/-- The whole fibre has its matrix isometry on every receiving ring. -/
theorem wholeRhoFibrePoint_matrix
    (g : L.wholeRhoFibreRing D →ₐ[A] R) :
    (L.unitMonoidMatrix D R
      (L.wholeRhoFibrePointEquiv D R g).val.val).transpose *
      L.gram.map (algebraMap A R) *
      L.unitMonoidMatrix D R
        (L.wholeRhoFibrePointEquiv D R g).val.val =
      L.gram.map (algebraMap A R) := by
  have h := L.stableTensorRhoDifference_matrix D R
    (L.wholeRhoFibrePointEquiv D R g).val.val.val.snd
  rw [(L.wholeRhoFibrePointEquiv D R g).property,map_zero] at h
  simpa only [L.unitMonoidMatrix_coordinates D R] using sub_eq_zero.mp h.symm
end LocalDensityMass.BasedLattice
