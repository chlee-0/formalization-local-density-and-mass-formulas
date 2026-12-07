import LocalDensityMass.Foundations.LatticeTheory.NormGeneratorPlane

/-! Two orthogonal binary planes with a shared norm group. The second
first diagonal is a*t²+2c. No claim that it is 2 or a normal-form certificate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Classical
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (L : BasedLattice A F 4) (D : DyadicBase A κ) (a d b f t c : A)
variable (hg : L.gram=!![a,1,0,0;1,2*d,0,0;0,0,b,1;0,0,1,2*f])
    (hb : b=a*t^2+2*c)
include hg

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem twoBinary_norm (x : Fin 4 → A) :
    L.Q x=a*(x 0)^2+2*x 0*x 1+2*d*(x 1)^2+
      b*(x 2)^2+2*x 2*x 3+2*f*(x 3)^2 := by
  simp [Q,h,hg,LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toBilin'_apply,Fin.sum_univ_succ]
  ring

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem twoBinary_determinant : L.gram.det=(1-2*a*d)*(1-2*b*f) := by
  rw [hg,Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix]
  norm_num [Fin.succAbove,Fin.ext_iff]
  ring

include hb in
/-- B_0 membership uses the sum of the two norm-generator coefficients. -/
theorem twoBinaryNormLattice_mem_iff (x : Fin 4 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔ (2 : A) ∣ a*(x 0+t*x 2)^2 := by
  change (∀ y, D.uniformizer^0 ∣ L.h x y) ∧ 2*D.uniformizer^0 ∣ L.Q x ↔ _
  simp only [pow_zero,mul_one,one_dvd,forall_const,true_and]
  have he : L.Q x=a*(x 0+t*x 2)^2+
      2*(x 0*x 1+d*(x 1)^2+c*(x 2)^2+x 2*x 3+f*(x 3)^2-a*x 0*t*x 2) := by
    rw [L.twoBinary_norm a d b f hg,hb]; ring
  rw [he]
  have ht : (2 : A) ∣ 2*(x 0*x 1+d*(x 1)^2+c*(x 2)^2+x 2*x 3+f*(x 3)^2-a*x 0*t*x 2) := dvd_mul_right _ _
  constructor
  · intro hx; simpa using dvd_sub hx ht
  · intro hx; exact dvd_add hx ht

variable (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1)
include hb ha hν ho

theorem twoBinaryNormLattice_mem_iff_pow_dvd (x : Fin 4 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔
      D.uniformizer^((D.ramificationIndex-ν+1)/2) ∣ x 0+t*x 2 := by
  rw [L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb,
    D.two_dvd_mul_sq_iff a (x 0+t*x 2) ν ha hν ho]

/-- The Q/2 is calculated before reduction. -/
theorem twoBinary_reducedQuadratic (x : L.normLattice D.uniformizer 0) :
    L.reducedIntegralQuadratic D 0 x =
      D.reduction (d+f*t^2)*(D.reduction (x.val 1))^2+
      D.reduction (c+a*t^2)*(D.reduction (x.val 2))^2+
      D.reduction (x.val 2)*D.reduction (x.val 3-t*x.val 1)+
      D.reduction f*(D.reduction (x.val 3-t*x.val 1))^2 := by
  have hd := (L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb x.val).mp x.property
  obtain ⟨ht,⟨u,hu⟩⟩ := D.two_dvd_mul_sq_deeper a (x.val 0+t*x.val 2) ν ha hν ho hd
  have hq : L.integralQValue D.uniformizer 0 x = D.uniformizer*u+
      x.val 0*x.val 1+d*(x.val 1)^2+c*(x.val 2)^2+x.val 2*x.val 3+
      f*(x.val 3)^2-a*x.val 0*t*x.val 2 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : A)≠0)
    rw [show 2*L.integralQValue D.uniformizer 0 x=L.Q x from
      by simpa using L.integralQValue_spec D.uniformizer 0 x]
    rw [L.twoBinary_norm a d b f hg,hb]
    linear_combination hu
  have hxred : D.reduction (x.val 0) = -D.reduction t*D.reduction (x.val 2) := by
    have hzero : D.reduction (x.val 0+t*x.val 2)=0 := by
      exact (show x.val 0+t*x.val 2 ∈ RingHom.ker D.reduction from
        by rw [D.reduction_kernel]; exact Ideal.mem_span_singleton.mpr ht)
    rw [map_add,map_mul] at hzero
    linear_combination hzero
  rw [reducedIntegralQuadratic_apply,hq]
  simp only [map_add,map_sub,map_mul,map_pow,D.reduction_uniformizer,zero_mul,zero_add,hxred]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  linear_combination h2 * (D.reduction f * (D.reduction t*D.reduction (x.val 3)*D.reduction (x.val 1) - (D.reduction t)^2*(D.reduction (x.val 1))^2))

/-- The coordinate shear retains the normalized quadratic. -/
theorem twoBinary_reducedPolar (x y : L.normLattice D.uniformizer 0) :
    QuadraticMap.polar (L.reducedIntegralQuadratic D 0) x y =
      D.reduction (x.val 2)*D.reduction (y.val 3-t*y.val 1)+
      D.reduction (x.val 3-t*x.val 1)*D.reduction (y.val 2) := by
  change L.reducedIntegralQuadratic D 0 (x+y)-L.reducedIntegralQuadratic D 0 x-
    L.reducedIntegralQuadratic D 0 y = _
  rw [L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho,
    L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho,
    L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho]
  simp only [Submodule.coe_add,Pi.add_apply,map_add,map_sub,map_mul,map_pow]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  linear_combination h2 * ((D.reduction d+D.reduction f*(D.reduction t)^2)*
    D.reduction (x.val 1)*D.reduction (y.val 1)+
    (D.reduction c+D.reduction a*(D.reduction t)^2)*D.reduction (x.val 2)*D.reduction (y.val 2)+
    D.reduction f*(D.reduction (x.val 3)-D.reduction t*D.reduction (x.val 1))*
    (D.reduction (y.val 3)-D.reduction t*D.reduction (y.val 1)))

/-- Exact quadratic and polar kernel, including unit norm generators. -/
theorem twoBinary_quadraticKernel_mem_iff (x : L.normLattice D.uniformizer 0) :
    x ∈ L.quadraticKernel D 0 ↔
      D.reduction (d+f*t^2)*(D.reduction (x.val 1))^2=0 ∧
      D.reduction (x.val 2)=0 ∧ D.reduction (x.val 3-t*x.val 1)=0 := by
  have hz : (![-t,0,1,0] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb _).mpr (by simp)
  have hr : (![0,0,0,1] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb _).mpr (by simp)
  constructor
  · intro hx
    have hz0 := hx.2 ⟨![0,0,0,1],hr⟩
    have hr0 := hx.2 ⟨![-t,0,1,0],hz⟩
    rw [L.twoBinary_reducedPolar D a d b f t c hg hb ν ha hν ho] at hz0 hr0
    simp only [Matrix.cons_val,map_zero,map_one,mul_one,mul_zero,sub_zero,sub_self,
      add_zero,zero_add] at hz0 hr0
    refine ⟨?_,hz0,hr0⟩
    have hq := hx.1
    rw [L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho,hz0,hr0] at hq
    simpa using hq
  · rintro ⟨hq,hz,hr⟩
    refine ⟨?_,?_⟩
    · rw [L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho,hz,hr,hq]
      simp
    · intro y
      rw [L.twoBinary_reducedPolar D a d b f t c hg hb ν ha hν ho,hz,hr]
      simp

omit hg hb ha hν ho in
def twoBinaryCoordinatesThree :
    letI := Module.compHom (Fin 3 → κ) D.reduction;
    L.normLattice D.uniformizer 0 →ₗ[A] (Fin 3 → κ) := by
  letI := Module.compHom (Fin 3 → κ) D.reduction
  exact {
    toFun := fun x => ![D.reduction (x.val 1),D.reduction (x.val 2),D.reduction (x.val 3-t*x.val 1)]
    map_add' := by intro x y; ext j; fin_cases j <;> simp [map_add,map_sub,mul_add]; ring
    map_smul' := by
      intro b x
      change ![D.reduction (b*x.val 1),D.reduction (b*x.val 2),D.reduction (b*x.val 3-t*(b*x.val 1))] = D.reduction b • ![D.reduction (x.val 1),D.reduction (x.val 2),D.reduction (x.val 3-t*x.val 1)]
      ext j; fin_cases j <;> simp [map_mul,map_sub]; ring }

omit hg hb ha hν ho in
def twoBinaryCoordinatesTwo :
    letI := Module.compHom (Fin 2 → κ) D.reduction;
    L.normLattice D.uniformizer 0 →ₗ[A] (Fin 2 → κ) := by
  letI := Module.compHom (Fin 2 → κ) D.reduction
  exact {
    toFun := fun x => ![D.reduction (x.val 2),D.reduction (x.val 3-t*x.val 1)]
    map_add' := by intro x y; ext j; fin_cases j <;> simp [map_add,map_sub,mul_add]; ring
    map_smul' := by
      intro b x
      change ![D.reduction (b*x.val 2),D.reduction (b*x.val 3-t*(b*x.val 1))] = D.reduction b • ![D.reduction (x.val 2),D.reduction (x.val 3-t*x.val 1)]
      ext j; fin_cases j <;> simp [map_mul,map_sub]; ring }

omit ha hν ho in
theorem twoBinaryCoordinatesThree_surjective : Function.Surjective (L.twoBinaryCoordinatesThree D t) := by
  intro y
  obtain ⟨v,hv⟩ := D.reduction_surjective (y 0)
  obtain ⟨z,hz⟩ := D.reduction_surjective (y 1)
  obtain ⟨r,hr⟩ := D.reduction_surjective (y 2)
  have hx : (![-t*z,v,z,r+t*v] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb _).mpr (by simp)
  refine ⟨⟨![-t*z,v,z,r+t*v],hx⟩,?_⟩
  ext j; fin_cases j <;> simp [twoBinaryCoordinatesThree,hv,hz,hr]

omit ha hν ho in
theorem twoBinaryCoordinatesTwo_surjective : Function.Surjective (L.twoBinaryCoordinatesTwo D t) := by
  intro y
  obtain ⟨z,hz⟩ := D.reduction_surjective (y 0)
  obtain ⟨r,hr⟩ := D.reduction_surjective (y 1)
  have hx : (![-t*z,0,z,r] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.twoBinaryNormLattice_mem_iff D a d b f t c hg hb _).mpr (by simp)
  refine ⟨⟨![-t*z,0,z,r],hx⟩,?_⟩
  ext j; fin_cases j <;> simp [twoBinaryCoordinatesTwo,hz,hr]

theorem twoBinaryCoordinatesThree_kernel (hd : IsUnit (d+f*t^2))
    (x : L.normLattice D.uniformizer 0) :
    L.twoBinaryCoordinatesThree D t x=0 ↔ x ∈ L.quadraticKernel D 0 := by
  rw [L.twoBinary_quadraticKernel_mem_iff D a d b f t c hg hb ν ha hν ho]
  have hdn : D.reduction (d+f*t^2)≠0 := (hd.map D.reduction).ne_zero
  constructor
  · intro hh
    have hy : D.reduction (x.val 1)=0 := congrFun hh 0
    have hz : D.reduction (x.val 2)=0 := congrFun hh 1
    have hr : D.reduction (x.val 3-t*x.val 1)=0 := congrFun hh 2
    simp [hy,hz,hr]
  · rintro ⟨hy,hz,hr⟩
    have hy' : D.reduction (x.val 1)=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left hdn)
    ext j; fin_cases j
    · exact hy'
    · exact hz
    · exact hr

theorem twoBinaryCoordinatesTwo_kernel (hd : ¬IsUnit (d+f*t^2))
    (x : L.normLattice D.uniformizer 0) :
    L.twoBinaryCoordinatesTwo D t x=0 ↔ x ∈ L.quadraticKernel D 0 := by
  rw [L.twoBinary_quadraticKernel_mem_iff D a d b f t c hg hb ν ha hν ho]
  have hd0 : D.reduction (d+f*t^2)=0 := by
    by_contra hh
    apply hd
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
    exact hh
  simp only [hd0,zero_mul,true_and]
  constructor
  · intro hh; exact ⟨congrFun hh 0,congrFun hh 1⟩
  · rintro ⟨hz,hr⟩
    ext j; fin_cases j
    · exact hz
    · exact hr

def twoBinaryResidualEquivThree (hd : IsUnit (d+f*t^2)) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] (Fin 3 → κ) :=
  L.residualCoordinateEquiv D (L.twoBinaryCoordinatesThree D t)
    (L.twoBinaryCoordinatesThree_surjective D a d b f t c hg hb)
    (L.twoBinaryCoordinatesThree_kernel D a d b f t c hg hb ν ha hν ho hd)

def twoBinaryResidualEquivTwo (hd : ¬IsUnit (d+f*t^2)) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] (Fin 2 → κ) :=
  L.residualCoordinateEquiv D (L.twoBinaryCoordinatesTwo D t)
    (L.twoBinaryCoordinatesTwo_surjective D a d b f t c hg hb)
    (L.twoBinaryCoordinatesTwo_kernel D a d b f t c hg hb ν ha hν ho hd)

theorem twoBinary_residualDimension :
    L.residualDimension D 0 = if IsUnit (d+f*t^2) then 3 else 2 := by
  letI := L.residualModule D 0
  split_ifs with hd
  · have h := (L.twoBinaryResidualEquivThree D a d b f t c hg hb ν ha hν ho hd).finrank_eq
    simpa [residualDimension] using h
  · have h := (L.twoBinaryResidualEquivTwo D a d b f t c hg hb ν ha hν ho hd).finrank_eq
    simpa [residualDimension] using h

theorem twoBinaryResidualEquivThree_quadratic (hd : IsUnit (d+f*t^2)) (z : L.Residual D 0) :
    let e := L.twoBinaryResidualEquivThree D a d b f t c hg hb ν ha hν ho hd
    L.residualQuadratic D 0 z = D.reduction (d+f*t^2)*(e z 0)^2+
      D.reduction (c+a*t^2)*(e z 1)^2+e z 1*e z 2+D.reduction f*(e z 2)^2 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) z
  exact L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho x

theorem twoBinaryResidualEquivTwo_quadratic (hd : ¬IsUnit (d+f*t^2)) (z : L.Residual D 0) :
    let e := L.twoBinaryResidualEquivTwo D a d b f t c hg hb ν ha hν ho hd
    L.residualQuadratic D 0 z = D.reduction (c+a*t^2)*(e z 0)^2+
      e z 0*e z 1+D.reduction f*(e z 1)^2 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) z
  have hd0 : D.reduction (d+f*t^2)=0 := by
    by_contra hh
    apply hd
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
    exact hh
  have hq := L.twoBinary_reducedQuadratic D a d b f t c hg hb ν ha hν ho x
  change L.reducedIntegralQuadratic D 0 x =
    D.reduction (c+a*t^2)*(D.reduction (x.val 2))^2+
      D.reduction (x.val 2)*D.reduction (x.val 3-t*x.val 1)+
      D.reduction f*(D.reduction (x.val 3-t*x.val 1))^2
  simpa only [hd0,zero_mul,zero_add] using hq

omit ha hν ho in
theorem twoBinary_detError_deep :
    D.uniformizer^(2*D.ramificationIndex) ∣ L.gram.det-(1-2*a*(d+f*t^2)) := by
  have h4 : D.uniformizer^(2*D.ramificationIndex) ∣ (4 : A) := by
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [D.uniformizer_irreducible.addVal_pow,show (4 : A)=2^2 from by norm_num,
      IsDiscreteValuationRing.addVal_pow,D.ramification_eq_valuation]
    simp [nsmul_eq_mul]
  rw [L.twoBinary_determinant a d b f hg]
  have he : (1-2*a*d)*(1-2*b*f)-(1-2*a*(d+f*t^2))=4*(a*d*b*f-c*f) := by
    rw [hb]; ring
  rw [he]
  exact dvd_mul_of_dvd_left h4 _

include D in
omit hb ha hν ho in
theorem twoBinary_det_isUnit : IsUnit L.gram.det := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
  change D.reduction L.gram.det≠0
  rw [L.twoBinary_determinant a d b f hg]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  simp [map_mul,map_sub,map_ofNat,h2]

theorem twoBinary_defect_eq_iff_unit :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) ↔ IsUnit (d+f*t^2) :=
  QuadraticDefect.exponent_eq_iff_unit_of_two_error (F := F) D L.gram.det a (d+f*t^2) ν
    ha hν ho (L.twoBinary_det_isUnit D a d b f hg)
    (L.twoBinary_detError_deep D a d b f t c hg hb)

/-- Rank-four parity with the signed determinant and arbitrary second norm. -/
theorem twoBinary_residualDimension_odd_iff_defect :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [L.twoBinary_defect_eq_iff_unit D a d b f t c hg hb ν ha hν ho,
    L.twoBinary_residualDimension D a d b f t c hg hb ν ha hν ho]
  split_ifs with hd
  · constructor
    · intro _; exact hd
    · intro _; exact ⟨1,by decide⟩
  · constructor
    · rintro ⟨k,hk⟩; omega
    · intro hh; exact (hd hh).elim

omit hg hb ha hν ho in
/-- Integral head/tail coordinate equivalence for rank four, with its inverse. -/
def fourBinaryCoordinates : (Fin 4 → A) ≃ₗ[A] ((Fin 2 → A) × (Fin 2 → A)) where
  toFun x := (![x 0,x 1],![x 2,x 3])
  invFun x := ![x.1 0,x.1 1,x.2 0,x.2 1]
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv x := by
    apply Prod.ext <;> ext j <;> fin_cases j <;> rfl
  map_add' x y := by apply Prod.ext <;> ext j <;> fin_cases j <;> rfl
  map_smul' b x := by apply Prod.ext <;> ext j <;> fin_cases j <;> rfl

omit hg hb ha hν ho in
/-- Literal two-plane lattice; determinant nonzero is derived from dyadic residue. -/
def twoBinaryNormalLattice (a d b f : A) : BasedLattice A F 4 where
  rank_pos := by decide
  gram := !![a,1,0,0;1,2*d,0,0;0,0,b,1;0,0,1,2*f]
  gram_symmetric := by ext i j; fin_cases i <;> fin_cases j <;> simp
  generic_det_ne_zero := by
    change ((algebraMap A F).mapMatrix (!![a,1,0,0;1,2*d,0,0;0,0,b,1;0,0,1,2*f])).det ≠ 0
    rw [← RingHom.map_det]
    have he : (!![a,1,0,0;1,2*d,0,0;0,0,b,1;0,0,1,2*f]).det=(1-2*a*d)*(1-2*b*f) := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix]
      norm_num [Fin.succAbove,Fin.ext_iff]
      ring
    rw [he]
    have hu : IsUnit ((1-2*a*d)*(1-2*b*f)) := by
      rw [← IsLocalRing.notMem_maximalIdeal,D.uniformizer_irreducible.maximalIdeal_eq,
        ← D.reduction_kernel]
      change D.reduction ((1-2*a*d)*(1-2*b*f)) ≠ 0
      have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
      simp [map_mul,map_sub,map_ofNat,h2]
    exact (hu.map (algebraMap A F)).ne_zero

omit hg hb ha hν ho in
/-- Q product isometry from constructed integral head/tail coordinates. -/
def twoBinarySourceIsometry (a d b f : A) (C : BasedLattice A F 2)
    (e : ((Fin 2 → A) × (Fin 2 → A)) ≃ₗ[A] (Fin 4 → A))
    (j : C.IntegralIsometry (binaryNormalLattice (F := F) D b f))
    (he : ∀ x y, L.h (e x) (e y)=(binaryNormalLattice (F := F) D a d).h x.1 y.1+C.h x.2 y.2) :
    (twoBinaryNormalLattice (F := F) D a d b f).IntegralIsometry L := by
  let N := twoBinaryNormalLattice (F := F) D a d b f
  let E := (fourBinaryCoordinates (A := A)).trans
    (((LinearEquiv.refl A (Fin 2 → A)).prodCongr j.symm.toLinearEquiv).trans e)
  exact {
    toLinearEquiv := E
    map_app' := by
      intro x
      change L.h (e (![x 0,x 1],j.symm ![x 2,x 3]))
        (e (![x 0,x 1],j.symm ![x 2,x 3]))=N.Q x
      rw [he]
      change (binaryNormalLattice (F := F) D a d).Q ![x 0,x 1]+
        C.Q (j.symm ![x 2,x 3])=N.Q x
      rw [j.symm.map_app,N.twoBinary_norm a d b f rfl,
        (binaryNormalLattice (F := F) D a d).binary_norm a d rfl,
        (binaryNormalLattice (F := F) D b f).binary_norm b f rfl]
      simp only [Matrix.cons_val]
      ring }

omit hg hb ha hν ho in
/-- The second binary norm belongs to the ambient norm group. -/
theorem twoBinary_second_normGroup (a d b f : A)
    (I : (twoBinaryNormalLattice (F := F) D a d b f).IntegralIsometry L) : b ∈ L.normGroup ⊤ := by
  let N := twoBinaryNormalLattice (F := F) D a d b f
  let x : Fin 4 → A := ![0,0,1,0]
  have hx : L.Q (I x)=b := by
    rw [I.map_app]
    rw [N.twoBinary_norm a d b f rfl]
    simp [x]
  refine ⟨⟨I x,by simp⟩,0,by simp,?_⟩
  change b=L.Q (I x)+2*0
  rw [hx]; ring

omit hg hb ha hν ho in
/-- Every rank-four constituent has a two-binary-plane isometry.
The norm-group relation is derived. The second first diagonal need not be 2. -/
theorem exists_twoBinaryNormalForm (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0<D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0=D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    ∃ a d b f t c : A, L.IsNormGenerator ⊤ a ∧
      IsDiscreteValuationRing.addVal A a=(L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ∞) ∧
      b=a*t^2+2*c ∧ Nonempty (L.IntegralIsometry (twoBinaryNormalLattice (F := F) D a d b f)) := by
  obtain ⟨a,d,r,C,e,hr,hgen,ha,hC,hW,he⟩ := L.exists_normGeneratorBinarySplitting D
    hM hν hω ho (by decide) (by decide)
  have hr2 : r=2 := by omega
  subst r
  obtain ⟨b,f,_,_,⟨j⟩⟩ := C.exists_binaryNormalForm D hC hW
  let I := L.twoBinarySourceIsometry D a d b f C e j he
  have hbg := L.twoBinary_second_normGroup D a d b f I
  obtain ⟨t,w,hw,ht⟩ := (L.normGroupDecomposition_of_generator ⊤ D hgen b).mp hbg
  rw [L.binary_weightIdeal_of_exponent D hω] at hw
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hw
  rw [hc] at ht
  exact ⟨a,d,b,f,t,c,hgen,ha,ht,⟨I.symm⟩⟩

omit hg hb ha hν ho in
/-- The rank-four source intrinsic radical criterion, with constructed integral
normal form and all-field defect. No normal-form certificate is supplied. -/
theorem intrinsicRadical_rankFour_odd_iff_defect (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0<D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0=D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F L.gram.det)=
          ((D.ramificationIndex+L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 : ℕ) : ℕ∞) := by
  obtain ⟨a,d,b,f,t,c,_,ha,hb,⟨j⟩⟩ := L.exists_twoBinaryNormalForm D hM hν hω ho
  have hdim := j.residualDimension D 0
  have hdef : QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F L.gram.det) = QuadraticDefect.exponent (A := A) D.uniformizer
        D.uniformizer_irreducible (algebraMap A F (twoBinaryNormalLattice (F := F) D a d b f).gram.det) := by
    have he := IntegralIsometry.signedDet_defect D j
    change QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(4/2)*((algebraMap A F).mapMatrix L.gram).det) =
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(4/2)*((algebraMap A F).mapMatrix
          (twoBinaryNormalLattice (F := F) D a d b f).gram).det) at he
    simpa only [Nat.reduceDiv,neg_one_sq,one_mul,RingHom.map_det] using he
  have hN := (twoBinaryNormalLattice (F := F) D a d b f).twoBinary_residualDimension_odd_iff_defect
    D a d b f t c rfl hb _ ha hν ho
  rw [hdim,hdef]
  exact hN

omit hg hb ha hν ho in
theorem intrinsicRadical_rankFour_dimension (hM : L.IsModular D.uniformizer 0)
    (hν : L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0<D.ramificationIndex)
    (hω : L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0=D.ramificationIndex)
    (ho : (D.ramificationIndex-L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0)%2=1) :
    L.residualDimension D 0=3 ∨ L.residualDimension D 0=2 := by
  obtain ⟨a,d,b,f,t,c,_,ha,hb,⟨j⟩⟩ := L.exists_twoBinaryNormalForm D hM hν hω ho
  rw [j.residualDimension D 0,
    twoBinary_residualDimension _ D a d b f t c rfl hb _ ha hν ho]
  split_ifs <;> simp

end LocalDensityMass.BasedLattice
