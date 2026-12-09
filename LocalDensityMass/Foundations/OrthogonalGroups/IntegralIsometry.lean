import LocalDensityMass.Foundations.OrthogonalGroups.RankFourRadical
import LocalDensityMass.Geometry.Residual.ResidualImage
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-! Integral isometries of the Q preserve h, canonical filtrations,
invariants and residual quadratic spaces. Normal-form existence is separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [CharZero A]
    {n m : ℕ} {L : BasedLattice A F n} {M : BasedLattice A F m}

/-- Mathlib's integral Q-isometry. No pairing certificate is stored. -/
abbrev IntegralIsometry (L : BasedLattice A F n) (M : BasedLattice A F m) :=
  L.Q.IsometryEquiv M.Q

namespace IntegralIsometry
variable (e : L.IntegralIsometry M)

theorem pairing (x y : Fin n → A) : M.h (e x) (e y) = L.h x y := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : A) ≠ 0)
  rw [← M.Q_polar,← L.Q_polar]
  unfold QuadraticMap.polar
  have he : e (x+y) = e x+e y := e.toLinearEquiv.map_add x y
  rw [← he,e.map_app,e.map_app,e.map_app]

theorem pairingLattice_mem (π : A) (i : ℕ) (x : Fin n → A) :
    e x ∈ M.pairingLattice π i ↔ x ∈ L.pairingLattice π i := by
  constructor
  · intro hx y
    rw [← e.pairing x y]
    exact hx (e y)
  · intro hx y
    obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
    change π^i ∣ M.h (e x) (e z)
    rw [e.pairing]
    exact hx z

theorem normLattice_mem (π : A) (i : ℕ) (x : Fin n → A) :
    e x ∈ M.normLattice π i ↔ x ∈ L.normLattice π i := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [e.pairingLattice_mem,e.map_app]

theorem pairingLattice_map (π : A) (i : ℕ) :
    (L.pairingLattice π i).map e.toLinearEquiv.toLinearMap = M.pairingLattice π i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (e.pairingLattice_mem π i x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact ⟨x,(e.pairingLattice_mem π i x).mp hy,rfl⟩

theorem normLattice_map (π : A) (i : ℕ) :
    (L.normLattice π i).map e.toLinearEquiv.toLinearMap = M.normLattice π i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (e.normLattice_mem π i x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact ⟨x,(e.normLattice_mem π i x).mp hy,rfl⟩

theorem pairingRadicalLattice_mem (π : A) (i : ℕ) (x : Fin n → A) :
    e x ∈ M.pairingRadicalLattice π i ↔ x ∈ L.pairingRadicalLattice π i := by
  constructor
  · rintro ⟨hx,hb⟩
    refine ⟨(e.pairingLattice_mem π i x).mp hx,?_⟩
    intro y hy
    rw [← e.pairing x y]
    exact hb (e y) ((e.pairingLattice_mem π i y).mpr hy)
  · rintro ⟨hx,hb⟩
    refine ⟨(e.pairingLattice_mem π i x).mpr hx,?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
    change π^(i+1) ∣ M.h (e x) (e z)
    rw [e.pairing]
    exact hb z ((e.pairingLattice_mem π i z).mp hy)

theorem pairingRadicalLattice_map (π : A) (i : ℕ) :
    (L.pairingRadicalLattice π i).map e.toLinearEquiv.toLinearMap =
      M.pairingRadicalLattice π i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (e.pairingRadicalLattice_mem π i x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact ⟨x,(e.pairingRadicalLattice_mem π i x).mp hy,rfl⟩

/-- Integral coordinates on every B_i. -/
def normEquiv (π : A) (i : ℕ) : L.normLattice π i ≃ₗ[A] M.normLattice π i where
  toFun x := ⟨e x,(e.normLattice_mem π i x).mpr x.property⟩
  invFun y := ⟨e.symm y,by
    exact (e.normLattice_mem π i (e.symm y)).mp
      (by change e.toLinearEquiv (e.toLinearEquiv.symm y) ∈ _
          rw [e.toLinearEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := by apply Subtype.ext; exact e.toLinearEquiv.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact e.toLinearEquiv.apply_symm_apply y
  map_add' x y := by apply Subtype.ext; exact e.toLinearEquiv.map_add x y
  map_smul' a x := by apply Subtype.ext; exact e.toLinearEquiv.map_smul a x

theorem scaleIdeal (S : Submodule A (Fin n → A)) :
    M.scaleIdeal (S.map e.toLinearEquiv.toLinearMap) = L.scaleIdeal S := by
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    obtain ⟨u,hu,heu⟩ := x.property
    obtain ⟨v,hv,hev⟩ := y.property
    change e u = (x : Fin m → A) at heu
    change e v = (y : Fin m → A) at hev
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),(e.pairing u v).symm.trans
      (congrArg₂ (fun p q => M.h p q) heu hev)⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨(⟨e x,⟨x,x.property,rfl⟩⟩,⟨e y,⟨y,y.property,rfl⟩⟩),e.pairing x y⟩

omit [CharZero A] in
theorem normIdeal (S : Submodule A (Fin n → A)) :
    M.normIdeal (S.map e.toLinearEquiv.toLinearMap) = L.normIdeal S := by
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,hu,heu⟩ := x.property
    change e u = (x : Fin m → A) at heu
    exact ⟨⟨u,hu⟩,(e.map_app u).symm.trans (congrArg M.Q heu)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨e x,⟨x,x.property,rfl⟩⟩,e.map_app x⟩

theorem normGroup (S : Submodule A (Fin n → A)) :
    M.normGroup (S.map e.toLinearEquiv.toLinearMap) = L.normGroup S := by
  ext a
  simp only [mem_normGroup_iff,e.scaleIdeal S]
  constructor
  · rintro ⟨x,b,hb,ha⟩
    obtain ⟨u,hu,heu⟩ := x.property
    refine ⟨⟨u,hu⟩,b,hb,?_⟩
    have heq : M.Q x = L.Q u := by
      rw [← heu]; exact e.map_app u
    exact ha.trans (congrArg (· + 2*b) heq)
  · rintro ⟨x,b,hb,ha⟩
    exact ⟨⟨e x,⟨x,x.property,rfl⟩⟩,b,hb,by simpa only [e.map_app] using ha⟩

theorem normGroupCore (S : Submodule A (Fin n → A)) :
    M.normGroupCore (S.map e.toLinearEquiv.toLinearMap) = L.normGroupCore S := by
  ext a
  change (∀ r, r*a ∈ M.normGroup _) ↔ (∀ r, r*a ∈ L.normGroup S)
  rw [e.normGroup]

theorem weightIdeal (S : Submodule A (Fin n → A)) (π : A) :
    M.weightIdeal (S.map e.toLinearEquiv.toLinearMap) π = L.weightIdeal S π := by
  rw [BasedLattice.weightIdeal,BasedLattice.weightIdeal,e.scaleIdeal,e.normGroupCore]

theorem isNormGenerator (S : Submodule A (Fin n → A)) (a : A) :
    M.IsNormGenerator (S.map e.toLinearEquiv.toLinearMap) a ↔ L.IsNormGenerator S a := by
  unfold IsNormGenerator
  rw [e.normGroup,e.normIdeal]

theorem integralQValue (π : A) (hπ : π ≠ 0) (i : ℕ) (x : L.normLattice π i) :
    M.integralQValue π i (e.normEquiv π i x) = L.integralQValue π i x := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0) (pow_ne_zero i hπ))
  rw [M.integralQValue_spec,L.integralQValue_spec]
  exact e.map_app x

variable {κ : Type*} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

theorem scaleExponent (S : Submodule A (Fin n → A)) (π : A) (hπ : Irreducible π) :
    M.scaleExponent (S.map e.toLinearEquiv.toLinearMap) π hπ = L.scaleExponent S π hπ := by
  rw [BasedLattice.scaleExponent,BasedLattice.scaleExponent,e.scaleIdeal]

omit [CharZero A] in
theorem normExponent (S : Submodule A (Fin n → A)) (π : A) (hπ : Irreducible π) :
    M.normExponent (S.map e.toLinearEquiv.toLinearMap) π hπ = L.normExponent S π hπ := by
  rw [BasedLattice.normExponent,BasedLattice.normExponent,e.normIdeal]

theorem weightExponent (S : Submodule A (Fin n → A)) (π : A) (hπ : Irreducible π) :
    M.weightExponent (S.map e.toLinearEquiv.toLinearMap) π hπ = L.weightExponent S π hπ := by
  rw [BasedLattice.weightExponent,BasedLattice.weightExponent,e.weightIdeal]

theorem reducedQuadratic (i : ℕ) (x : L.normLattice D.uniformizer i) :
    M.reducedIntegralQuadratic D i (e.normEquiv D.uniformizer i x) =
      L.reducedIntegralQuadratic D i x :=
  congrArg D.reduction (e.integralQValue D.uniformizer D.uniformizer_irreducible.ne_zero i x)

theorem quadraticKernel (i : ℕ) :
    (L.quadraticKernel D i).map (e.normEquiv D.uniformizer i).toLinearMap =
      M.quadraticKernel D i := by
  let f := e.normEquiv D.uniformizer i
  have hp : ∀ x y, QuadraticMap.polar (M.reducedIntegralQuadratic D i) (f x) (f y) =
      QuadraticMap.polar (L.reducedIntegralQuadratic D i) x y := by
    intro x y
    have hq : ∀ x, M.reducedIntegralQuadratic D i (f x) =
        L.reducedIntegralQuadratic D i x := e.reducedQuadratic D i
    unfold QuadraticMap.polar
    rw [← f.map_add,hq,hq,hq]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(e.reducedQuadratic D i x).trans hx.1,?_⟩
    intro y
    obtain ⟨w,rfl⟩ := f.surjective y
    exact (hp x w).trans (hx.2 w)
  · intro hz
    refine ⟨f.symm z,⟨?_,?_⟩,f.apply_symm_apply z⟩
    · exact (e.reducedQuadratic D i (f.symm z)).symm.trans
        (by change M.reducedIntegralQuadratic D i (f (f.symm z)) = 0
            rw [f.apply_symm_apply]; exact hz.1)
    · intro y
      rw [← hp,f.apply_symm_apply]
      exact hz.2 (f y)

def residualEquivA (i : ℕ) : L.Residual D i ≃ₗ[A] M.Residual D i :=
  Submodule.Quotient.equiv _ _ (e.normEquiv D.uniformizer i) (e.quadraticKernel D i)

/-- The residue actions make the transported quotient map κ-linear. -/
def residualEquiv (i : ℕ) :
    letI := L.residualModule D i
    letI := M.residualModule D i
    L.Residual D i ≃ₗ[κ] M.Residual D i := by
  let f := e.residualEquivA D i
  let g := ResidueScalars.linear D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (M.quadraticKernel D i)
      (fun x => M.piMultiple_le_quadraticKernel D i (M.pi_smul_mem D i x))) f.toLinearMap
  exact LinearEquiv.ofBijective g f.bijective

@[simp] theorem residualEquiv_mk (i : ℕ) (x : L.normLattice D.uniformizer i) :
    e.residualEquiv D i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e.normEquiv D.uniformizer i x) := rfl

theorem residualEquiv_quadratic (i : ℕ) (z : L.Residual D i) :
    M.residualQuadratic D i (e.residualEquiv D i z) = L.residualQuadratic D i z := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) z
  rw [residualEquiv_mk]
  exact e.reducedQuadratic D i x

/-- A library quadratic isometry on the residue spaces, not just a
dimension equality or an abstract finite-space bijection. -/
def residualIsometry (i : ℕ) :
    letI := L.residualModule D i
    letI := M.residualModule D i
    (L.residualQuadratic D i).IsometryEquiv (M.residualQuadratic D i) := by
  letI := L.residualModule D i
  letI := M.residualModule D i
  exact { toLinearEquiv := e.residualEquiv D i
          map_app' := e.residualEquiv_quadratic D i }

include e in
theorem residualDimension (i : ℕ) : L.residualDimension D i = M.residualDimension D i := by
  letI := L.residualModule D i
  letI := M.residualModule D i
  exact (residualEquiv e D i).finrank_eq

variable {N : BasedLattice A F n} (f : L.IntegralIsometry N)

omit [IsDiscreteValuationRing A] in
/-- The integral coordinate change gives the Gram congruence. -/
theorem gram_congruence :
    L.gram = (LinearMap.toMatrix' f.toLinearEquiv.toLinearMap)ᵀ * N.gram *
      LinearMap.toMatrix' f.toLinearEquiv.toLinearMap := by
  have he : N.h.comp f.toLinearEquiv.toLinearMap f.toLinearEquiv.toLinearMap = L.h := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact f.pairing x y
  have hm := congrArg LinearMap.BilinForm.toMatrix' he
  rw [LinearMap.BilinForm.toMatrix'_comp] at hm
  simpa only [h,LinearMap.BilinForm.toMatrix'_toBilin'] using hm.symm

omit [CharZero A] [IsDiscreteValuationRing A] in
/-- Bijective integral coordinates force the determinant ratio to be a unit square. -/
theorem coordinate_det_isUnit : IsUnit (LinearMap.toMatrix' f.toLinearEquiv.toLinearMap).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨x,hx⟩ := f.toLinearEquiv.surjective y
  exact ⟨x,by rw [LinearMap.toMatrix'_mulVec]; exact hx⟩

omit [IsDiscreteValuationRing A] in
theorem det_square : L.gram.det = N.gram.det *
    (LinearMap.toMatrix' f.toLinearEquiv.toLinearMap).det^2 := by
  rw [f.gram_congruence,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

include f in
omit [IsDiscreteValuationRing A] in
/-- Same-rank isometry preserves the signed determinant square class, at all ranks. -/
theorem signedDet_square : ∃ u : Aˣ,
    (-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det =
      ((-1 : F)^(n/2)*(N.gram.map (algebraMap A F)).det)*
        (algebraMap A F (u : A))^2 := by
  obtain ⟨u,hu⟩ := f.coordinate_det_isUnit
  refine ⟨u,?_⟩
  change (-1 : F)^(n/2)*((algebraMap A F).mapMatrix L.gram).det =
    ((-1 : F)^(n/2)*((algebraMap A F).mapMatrix N.gram).det)*
      (algebraMap A F (u : A))^2
  rw [← RingHom.map_det,← RingHom.map_det,f.det_square,map_mul,map_pow,← hu]
  ring

include f in
/-- Normalized defects are invariant, retaining infinity. -/
theorem signedDet_defect :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^(n/2)*(N.gram.map (algebraMap A F)).det) := by
  obtain ⟨u,hu⟩ := f.signedDet_square
  rw [hu]
  exact QuadraticDefect.exponent_square_mul D.uniformizer D.uniformizer_irreducible _ _
    (by simpa only [map_zero] using (IsFractionRing.injective A F).ne u.ne_zero)

end IntegralIsometry

variable {κ : Type*} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- Binary normal-form application: an integral isometry suffices; its
existence is not assumed for arbitrary even-rank lattices. -/
theorem binary_isometry_residualDimension {L P : BasedLattice A F 2}
    (e : L.IntegralIsometry P) (a d : A) (hg : P.gram=!![a,1;1,2*d])
    (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1) :
    L.residualDimension D 0 = if IsUnit d then 1 else 0 := by
  rw [IntegralIsometry.residualDimension e D 0]
  exact P.binary_residualDimension D a d hg ν ha hν ho

/-- The binary source determinant criterion is invariant under integral basis change. -/
theorem binary_isometry_odd_iff_defect {L P : BasedLattice A F 2}
    (e : L.IntegralIsometry P) (a d : A) (hg : P.gram=!![a,1;1,2*d])
    (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1) :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (-L.gram.det))=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  have hd : QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (-L.gram.det)) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (-P.gram.det)) := by
    have he := IntegralIsometry.signedDet_defect D e
    change QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(2/2)*((algebraMap A F).mapMatrix L.gram).det) =
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(2/2)*((algebraMap A F).mapMatrix P.gram).det) at he
    simpa only [Nat.reduceDiv,pow_one,neg_one_mul,map_neg,RingHom.map_det] using
      he
  rw [IntegralIsometry.residualDimension e D 0,hd]
  exact P.binary_residualDimension_odd_iff_defect D a d hg ν ha hν ho

/-- Rank-four source dimension transported through an integral normal form. -/
theorem rankFour_isometry_residualDimension {L P : BasedLattice A F 4}
    (e : L.IntegralIsometry P) (a d ρ : A)
    (hg : P.gram=!![a,1,0,0;1,2*d,0,0;0,0,2,1;0,0,1,2*ρ])
    (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1) :
    L.residualDimension D 0 = if IsUnit d then 3 else 2 := by
  rw [IntegralIsometry.residualDimension e D 0]
  exact P.rankFour_residualDimension D a d ρ hg ν ha hν ho

/-- Rank-four isometry preserves the all-field product determinant criterion. -/
theorem rankFour_isometry_odd_iff_defect {L P : BasedLattice A F 4}
    (e : L.IntegralIsometry P) (a d ρ : A)
    (hg : P.gram=!![a,1,0,0;1,2*d,0,0;0,0,2,1;0,0,1,2*ρ])
    (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1) :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  have hd : QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F L.gram.det) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F P.gram.det) := by
    have he := IntegralIsometry.signedDet_defect D e
    change QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(4/2)*((algebraMap A F).mapMatrix L.gram).det) =
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(4/2)*((algebraMap A F).mapMatrix P.gram).det) at he
    simpa only [Nat.reduceDiv,neg_one_sq,one_mul,RingHom.map_det] using
      he
  rw [IntegralIsometry.residualDimension e D 0,hd]
  exact P.rankFour_residualDimension_odd_iff_defect D a d ρ hg ν ha hν ho

end LocalDensityMass.BasedLattice
