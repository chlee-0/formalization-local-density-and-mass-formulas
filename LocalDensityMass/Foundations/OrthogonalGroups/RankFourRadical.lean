import LocalDensityMass.Foundations.OrthogonalGroups.BinaryRadical

/-! Rank-four planes. Coordinates and the Gram equation
are explicit. No normal-form existence is asserted. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Classical
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]

/-- The second plane's residual quadratic form. -/
def residuePlaneQuadratic (r : κ) : QuadraticForm κ (Fin 2 → κ) :=
  (Matrix.toBilin' !![1,1;0,r]).toQuadraticMap

omit [Fintype κ] [CharP κ 2] in
@[simp] theorem residuePlaneQuadratic_apply (r : κ) (x : Fin 2 → κ) :
    residuePlaneQuadratic r x=(x 0)^2+x 0*x 1+r*(x 1)^2 := by
  simp [residuePlaneQuadratic,LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toBilin'_apply,Fin.sum_univ_two]
  ring

omit [Fintype κ] in
theorem residuePlaneQuadratic_polar (r : κ) (x y : Fin 2 → κ) :
    QuadraticMap.polar (residuePlaneQuadratic r) x y=x 0*y 1+x 1*y 0 := by
  change residuePlaneQuadratic r (x+y)-residuePlaneQuadratic r x-residuePlaneQuadratic r y = _
  simp only [residuePlaneQuadratic_apply,Pi.add_apply]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  linear_combination h2*(x 0*y 0+r*x 1*y 1)

omit [Fintype κ] in
/-- Nondegeneracy is proved on the plane. It is not transferred to
arbitrary residual spaces. -/
theorem residuePlaneQuadratic_nondegenerate (r : κ) :
    (residuePlaneQuadratic r).polarBilin.Nondegenerate := by
  have hleft : ∀ x : Fin 2 → κ, (∀ y, QuadraticMap.polar (residuePlaneQuadratic r) x y=0) → x=0 := by
    intro x hx
    have hz := hx ![0,1]
    have ht := hx ![1,0]
    rw [residuePlaneQuadratic_polar] at hz ht
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,add_zero,zero_add] at hz ht
    ext j; fin_cases j <;> assumption
  constructor
  · exact hleft
  · intro y hy
    apply hleft y
    intro x
    rw [QuadraticMap.polar_comm]
    exact hy x

/-- Coordinate reductions induce a residue-linear equivalence only
when their surjectivity and exact simultaneous quadratic kernel are proved. -/
def residualTargetEquiv {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
    {W : Type*} [AddCommGroup W] [Module κ W]
    (f : letI := Module.compHom W D.reduction;
      L.normLattice D.uniformizer 0 →ₗ[A] W)
    (hf : Function.Surjective f)
    (hk : ∀ x, f x=0 ↔ x ∈ L.quadraticKernel D 0) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] W := by
  letI := L.residualModule D 0
  letI := Module.compHom W D.reduction
  let q := (L.quadraticKernel D 0).liftQ f (fun x hx => (hk x).mpr hx)
  let g : L.Residual D 0 →ₗ[κ] W := {
    toFun := q
    map_add' := q.map_add
    map_smul' := by
      intro a z
      obtain ⟨b,rfl⟩ := D.reduction_surjective a
      rw [show D.reduction b • z = b • z from ResidueScalars.module_map_smul
        D.reduction D.reduction_surjective
          (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
            (L.quadraticKernel D 0)
            (fun x => L.piMultiple_le_quadraticKernel D 0 (L.pi_smul_mem D 0 x))) b z]
      exact q.map_smul b z }
  apply LinearEquiv.ofBijective g
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) z
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((hk x).mp hz)
  · intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨Submodule.Quotient.mk x,hx⟩

/-- Coordinate-space specialization of the target quotient equivalence. -/
def residualCoordinateEquiv {n k : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
    (f : letI := Module.compHom (Fin k → κ) D.reduction;
      L.normLattice D.uniformizer 0 →ₗ[A] (Fin k → κ))
    (hf : Function.Surjective f)
    (hk : ∀ x, f x=0 ↔ x ∈ L.quadraticKernel D 0) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] (Fin k → κ) :=
  L.residualTargetEquiv D f hf hk

@[simp] theorem residualCoordinateEquiv_mk {n k : ℕ} (L : BasedLattice A F n)
    (D : DyadicBase A κ)
    (f : letI := Module.compHom (Fin k → κ) D.reduction;
      L.normLattice D.uniformizer 0 →ₗ[A] (Fin k → κ))
    (hf : Function.Surjective f) (hk : ∀ x, f x=0 ↔ x ∈ L.quadraticKernel D 0)
    (x : L.normLattice D.uniformizer 0) :
    L.residualCoordinateEquiv D f hf hk (Submodule.Quotient.mk x) = f x := rfl

variable (L : BasedLattice A F 4) (D : DyadicBase A κ) (a d ρ : A)
variable (hg : L.gram = !![a,1,0,0;1,2*d,0,0;0,0,2,1;0,0,1,2*ρ])
include hg

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The orthogonal pairing, not its quadratic polar. -/
theorem rankFour_pairing (x y : Fin 4 → A) :
    L.h x y = a*x 0*y 0+x 0*y 1+x 1*y 0+2*d*x 1*y 1+
      2*x 2*y 2+x 2*y 3+x 3*y 2+2*ρ*x 3*y 3 := by
  simp [h,hg,Matrix.toBilin'_apply,Fin.sum_univ_succ]
  ring

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem rankFour_norm (x : Fin 4 → A) :
    L.Q x = a*(x 0)^2+2*x 0*x 1+2*d*(x 1)^2+
      2*(x 2)^2+2*x 2*x 3+2*ρ*(x 3)^2 := by
  change L.h x x = _
  rw [L.rankFour_pairing a d ρ hg]
  ring

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- In even rank four the signed determinant is the determinant itself. -/
theorem rankFour_signedDeterminant :
    L.gram.det = (1-2*a*d)*(1-4*ρ) := by
  rw [hg,Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix]
  norm_num [Fin.succAbove,Fin.ext_iff]
  ring

/-- The second plane's norm is divisible by two, so B_0 membership is
exactly the first plane's condition; no cancellation premise is supplied. -/
theorem rankFourNormLattice_mem_iff (x : Fin 4 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔ (2 : A) ∣ a*(x 0)^2 := by
  change (∀ y, D.uniformizer^0 ∣ L.h x y) ∧ 2*D.uniformizer^0 ∣ L.Q x ↔ _
  simp only [pow_zero,mul_one,one_dvd,forall_const,true_and]
  rw [L.rankFour_norm a d ρ hg]
  have ht : (2 : A) ∣ 2*x 0*x 1+2*d*(x 1)^2+
      2*(x 2)^2+2*x 2*x 3+2*ρ*(x 3)^2 :=
    ⟨x 0*x 1+d*(x 1)^2+(x 2)^2+x 2*x 3+ρ*(x 3)^2,by ring⟩
  have he : a*(x 0)^2+2*x 0*x 1+2*d*(x 1)^2+
      2*(x 2)^2+2*x 2*x 3+2*ρ*(x 3)^2 = a*(x 0)^2+
      (2*x 0*x 1+2*d*(x 1)^2+2*(x 2)^2+2*x 2*x 3+2*ρ*(x 3)^2) := by ring
  rw [he]
  constructor
  · intro hx; simpa using dvd_sub hx ht
  · intro hx; exact dvd_add hx ht

variable (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a = (ν : ℕ∞))
    (hν : ν < D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1)
include ha hν ho

/-- B_0 coordinates in both displayed rank-four source forms. -/
theorem rankFourNormLattice_mem_iff_pow_dvd (x : Fin 4 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔
      D.uniformizer^((D.ramificationIndex-ν+1)/2) ∣ x 0 := by
  rw [L.rankFourNormLattice_mem_iff D a d ρ hg,
    D.two_dvd_mul_sq_iff a (x 0) ν ha hν ho]

/-- Q/2 splits into the first plane's square and the second plane's
nondegenerate residual quadratic polynomial. -/
theorem rankFour_reducedQuadratic (x : L.normLattice D.uniformizer 0) :
    L.reducedIntegralQuadratic D 0 x =
      D.reduction d*(D.reduction (x.val 1))^2+(D.reduction (x.val 2))^2+
        D.reduction (x.val 2)*D.reduction (x.val 3)+
        D.reduction ρ*(D.reduction (x.val 3))^2 := by
  have hd := (L.rankFourNormLattice_mem_iff D a d ρ hg x.val).mp x.property
  obtain ⟨ht,⟨b,hb⟩⟩ := D.two_dvd_mul_sq_deeper a (x.val 0) ν ha hν ho hd
  have hq : L.integralQValue D.uniformizer 0 x =
      D.uniformizer*b+x.val 0*x.val 1+d*(x.val 1)^2+
      (x.val 2)^2+x.val 2*x.val 3+ρ*(x.val 3)^2 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : A) ≠ 0)
    rw [show 2*L.integralQValue D.uniformizer 0 x = L.Q x from
      by simpa using L.integralQValue_spec D.uniformizer 0 x]
    rw [L.rankFour_norm a d ρ hg,hb]
    ring
  have htred : D.reduction (x.val 0) = 0 := by
    have hm : x.val 0 ∈ RingHom.ker D.reduction := by
      rw [D.reduction_kernel]; exact Ideal.mem_span_singleton.mpr ht
    exact hm
  rw [reducedIntegralQuadratic_apply,hq]
  simp [map_add,map_mul,map_pow,D.reduction_uniformizer,htred]

/-- The first plane has zero polar. The second has its hyperbolic
matrix modulo pi, independently of rho. -/
theorem rankFour_reducedPolar (x y : L.normLattice D.uniformizer 0) :
    QuadraticMap.polar (L.reducedIntegralQuadratic D 0) x y =
      D.reduction (x.val 2)*D.reduction (y.val 3)+
      D.reduction (x.val 3)*D.reduction (y.val 2) := by
  change L.reducedIntegralQuadratic D 0 (x+y)-L.reducedIntegralQuadratic D 0 x-
    L.reducedIntegralQuadratic D 0 y = _
  rw [L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho,
    L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho,
    L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho]
  simp only [Submodule.coe_add,Pi.add_apply,map_add]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  linear_combination h2 * (D.reduction d*D.reduction (x.val 1)*D.reduction (y.val 1)+
    D.reduction (x.val 2)*D.reduction (y.val 2)+
    D.reduction ρ*D.reduction (x.val 3)*D.reduction (y.val 3))

/-- Exact simultaneous quadratic/polar kernel, with the zero first-plane
residue and arbitrary second-plane rho retained. -/
theorem rankFour_quadraticKernel_mem_iff (x : L.normLattice D.uniformizer 0) :
    x ∈ L.quadraticKernel D 0 ↔
      D.reduction d*(D.reduction (x.val 1))^2=0 ∧
      D.reduction (x.val 2)=0 ∧ D.reduction (x.val 3)=0 := by
  have h2 : (![0,0,1,0] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.rankFourNormLattice_mem_iff D a d ρ hg _).mpr (by simp)
  have h3 : (![0,0,0,1] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.rankFourNormLattice_mem_iff D a d ρ hg _).mpr (by simp)
  constructor
  · intro hx
    have hz := hx.2 ⟨![0,0,0,1],h3⟩
    have ht := hx.2 ⟨![0,0,1,0],h2⟩
    rw [L.rankFour_reducedPolar D a d ρ hg ν ha hν ho] at hz ht
    simp only [Matrix.cons_val,
      map_zero,map_one,mul_one,mul_zero,add_zero,zero_add] at hz ht
    refine ⟨?_,hz,ht⟩
    have hq := hx.1
    rw [L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho,hz,ht] at hq
    simpa using hq
  · rintro ⟨hq,hz,ht⟩
    refine ⟨?_,?_⟩
    · rw [L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho,hz,ht,hq]
      simp
    · intro y
      rw [L.rankFour_reducedPolar D a d ρ hg ν ha hν ho,hz,ht]
      simp

omit hg ha hν ho in
/-- Reduction of the three effective coordinates, before quotienting. -/
def rankFourCoordinatesThree :
    letI := Module.compHom (Fin 3 → κ) D.reduction;
    L.normLattice D.uniformizer 0 →ₗ[A] (Fin 3 → κ) := by
  letI := Module.compHom (Fin 3 → κ) D.reduction
  exact {
    toFun := fun x => ![D.reduction (x.val 1),D.reduction (x.val 2),D.reduction (x.val 3)]
    map_add' := by intro x y; ext j; fin_cases j <;> simp [map_add]
    map_smul' := by
      intro b x
      change ![D.reduction (b*x.val 1),D.reduction (b*x.val 2),D.reduction (b*x.val 3)] =
        D.reduction b • ![D.reduction (x.val 1),D.reduction (x.val 2),D.reduction (x.val 3)]
      ext j; fin_cases j <;> simp [map_mul] }

omit hg ha hν ho in
/-- The second plane's two coordinates when the first residue vanishes. -/
def rankFourCoordinatesTwo :
    letI := Module.compHom (Fin 2 → κ) D.reduction;
    L.normLattice D.uniformizer 0 →ₗ[A] (Fin 2 → κ) := by
  letI := Module.compHom (Fin 2 → κ) D.reduction
  exact {
    toFun := fun x => ![D.reduction (x.val 2),D.reduction (x.val 3)]
    map_add' := by intro x y; ext j; fin_cases j <;> simp [map_add]
    map_smul' := by
      intro b x
      change ![D.reduction (b*x.val 2),D.reduction (b*x.val 3)] =
        D.reduction b • ![D.reduction (x.val 2),D.reduction (x.val 3)]
      ext j; fin_cases j <;> simp [map_mul] }

omit ha hν ho in
theorem rankFourCoordinatesThree_surjective : Function.Surjective (L.rankFourCoordinatesThree D) := by
  intro y
  obtain ⟨b,hb⟩ := D.reduction_surjective (y 0)
  obtain ⟨c,hc⟩ := D.reduction_surjective (y 1)
  obtain ⟨t,ht⟩ := D.reduction_surjective (y 2)
  have hx : (![0,b,c,t] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.rankFourNormLattice_mem_iff D a d ρ hg _).mpr (by simp)
  refine ⟨⟨![0,b,c,t],hx⟩,?_⟩
  ext j; fin_cases j <;> simp [rankFourCoordinatesThree,hb,hc,ht]

omit ha hν ho in
theorem rankFourCoordinatesTwo_surjective : Function.Surjective (L.rankFourCoordinatesTwo D) := by
  intro y
  obtain ⟨c,hc⟩ := D.reduction_surjective (y 0)
  obtain ⟨t,ht⟩ := D.reduction_surjective (y 1)
  have hx : (![0,0,c,t] : Fin 4 → A) ∈ L.normLattice D.uniformizer 0 :=
    (L.rankFourNormLattice_mem_iff D a d ρ hg _).mpr (by simp)
  refine ⟨⟨![0,0,c,t],hx⟩,?_⟩
  ext j; fin_cases j <;> simp [rankFourCoordinatesTwo,hc,ht]

theorem rankFourCoordinatesThree_kernel (hd : IsUnit d)
    (x : L.normLattice D.uniformizer 0) :
    L.rankFourCoordinatesThree D x=0 ↔ x ∈ L.quadraticKernel D 0 := by
  rw [L.rankFour_quadraticKernel_mem_iff D a d ρ hg ν ha hν ho]
  have hdn : D.reduction d≠0 := by
    intro hz
    exact (hd.map D.reduction).ne_zero hz
  constructor
  · intro hz
    have hy : D.reduction (x.val 1)=0 := congrFun hz 0
    have ht : D.reduction (x.val 2)=0 := congrFun hz 1
    have hu : D.reduction (x.val 3)=0 := congrFun hz 2
    simp [hy,ht,hu]
  · rintro ⟨hy,ht,hu⟩
    have hy' : D.reduction (x.val 1)=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left hdn)
    ext j; fin_cases j <;> simp [rankFourCoordinatesThree,hy',ht,hu]

theorem rankFourCoordinatesTwo_kernel (hd : ¬IsUnit d)
    (x : L.normLattice D.uniformizer 0) :
    L.rankFourCoordinatesTwo D x=0 ↔ x ∈ L.quadraticKernel D 0 := by
  rw [L.rankFour_quadraticKernel_mem_iff D a d ρ hg ν ha hν ho]
  have hd0 : D.reduction d=0 := by
    by_contra hn
    apply hd
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
    exact hn
  simp only [hd0,zero_mul,true_and]
  constructor
  · intro hz; exact ⟨congrFun hz 0,congrFun hz 1⟩
  · rintro ⟨ht,hu⟩
    ext j; fin_cases j <;> simp [rankFourCoordinatesTwo,ht,hu]

/-- Residue-linear transport to the three-coordinate orthogonal
quadratic space when the first plane contributes a nonzero line. -/
def rankFourResidualEquivThree (hd : IsUnit d) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] (Fin 3 → κ) :=
  L.residualCoordinateEquiv D (L.rankFourCoordinatesThree D)
    (L.rankFourCoordinatesThree_surjective D a d ρ hg)
    (L.rankFourCoordinatesThree_kernel D a d ρ hg ν ha hν ho hd)

/-- Residue-linear transport to the nondegenerate second plane
when the first plane's entire quadratic value vanishes. -/
def rankFourResidualEquivTwo (hd : ¬IsUnit d) :
    letI := L.residualModule D 0
    L.Residual D 0 ≃ₗ[κ] (Fin 2 → κ) :=
  L.residualCoordinateEquiv D (L.rankFourCoordinatesTwo D)
    (L.rankFourCoordinatesTwo_surjective D a d ρ hg)
    (L.rankFourCoordinatesTwo_kernel D a d ρ hg ν ha hν ho hd)

/-- Exact rank-four residual dimension, including d=0 and rho=0. -/
theorem rankFour_residualDimension :
    L.residualDimension D 0 = if IsUnit d then 3 else 2 := by
  letI := L.residualModule D 0
  split_ifs with hd
  · have h := (L.rankFourResidualEquivThree D a d ρ hg ν ha hν ho hd).finrank_eq
    simpa [residualDimension] using h
  · have h := (L.rankFourResidualEquivTwo D a d ρ hg ν ha hν ho hd).finrank_eq
    simpa [residualDimension] using h

/-- Quadratic-preserving transport in the dimension-three case. -/
theorem rankFourResidualEquivThree_quadratic (hd : IsUnit d) (z : L.Residual D 0) :
    let e := L.rankFourResidualEquivThree D a d ρ hg ν ha hν ho hd
    L.residualQuadratic D 0 z = D.reduction d*(e z 0)^2+(e z 1)^2+
      e z 1*e z 2+D.reduction ρ*(e z 2)^2 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) z
  exact L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho x

/-- Quadratic-preserving transport in the dimension-two case. -/
theorem rankFourResidualEquivTwo_quadratic (hd : ¬IsUnit d) (z : L.Residual D 0) :
    let e := L.rankFourResidualEquivTwo D a d ρ hg ν ha hν ho hd
    L.residualQuadratic D 0 z = (e z 0)^2+e z 0*e z 1+D.reduction ρ*(e z 1)^2 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) z
  have hd0 : D.reduction d=0 := by
    by_contra hn
    apply hd
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
    exact hn
  have hq := L.rankFour_reducedQuadratic D a d ρ hg ν ha hν ho x
  change L.reducedIntegralQuadratic D 0 x =
    (D.reduction ((x : Fin 4 → A) 2))^2+
      D.reduction ((x : Fin 4 → A) 2)*D.reduction ((x : Fin 4 → A) 3)+
      D.reduction ρ*(D.reduction ((x : Fin 4 → A) 3))^2
  simpa only [hd0,zero_mul,zero_add] using hq

/-- Orthogonal dimension transport: the second plane adds two. -/
theorem rankFour_residualDimension_eq_binary_add_two (P : BasedLattice A F 2)
    (hP : P.gram=!![a,1;1,2*d]) :
    L.residualDimension D 0 = P.residualDimension D 0+2 := by
  rw [L.rankFour_residualDimension D a d ρ hg ν ha hν ho,
    P.binary_residualDimension D a d hP ν ha hν ho]
  split_ifs <;> rfl

omit ha hν ho in
/-- The signed determinant product differs from the first signed
binary determinant only at depth at least 2e. -/
theorem rankFour_detError_deep :
    D.uniformizer^(2*D.ramificationIndex) ∣ L.gram.det-(1-2*a*d) := by
  have h4 : D.uniformizer^(2*D.ramificationIndex) ∣ (4 : A) := by
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [D.uniformizer_irreducible.addVal_pow,show (4 : A)=2^2 from by norm_num,
      IsDiscreteValuationRing.addVal_pow,D.ramification_eq_valuation]
    simp [nsmul_eq_mul]
  rw [L.rankFour_signedDeterminant a d ρ hg]
  have he : (1-2*a*d)*(1-4*ρ)-(1-2*a*d)=4*(-ρ*(1-2*a*d)) := by ring
  rw [he]
  exact dvd_mul_of_dvd_left h4 _

include D in
omit ha hν ho in
theorem rankFour_det_isUnit : IsUnit L.gram.det := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
  change D.reduction L.gram.det≠0
  rw [L.rankFour_signedDeterminant a d ρ hg,map_mul,map_sub,map_sub,
    map_mul,map_mul,map_mul,map_ofNat,map_ofNat,map_one]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  have h4 : (4 : κ)=0 := by
    calc (4 : κ)=2*2 := by norm_num
         _=0 := by rw [h2,zero_mul]
  simp [h2,h4]

omit ha hν ho in
/-- Source dual-defined unimodularity is derived from the rank-four
Gram, rather than supplied with its normal-form equation. -/
theorem rankFour_unimodular : L.IsModular D.uniformizer 0 :=
  (ScaledUnimodularGram.ofDetFactorization L.gram (L.rankFour_det_isUnit D a d ρ hg)
    (by simp : L.gram=D.uniformizer^0 • L.gram)).isModular D.uniformizer_irreducible.ne_zero

omit hg ha hν ho in
/-- A unit near 1-2ag is detected at odd depth e+nu, with infinity retained.
The perturbation has integral depth at least 2e. -/
theorem _root_.LocalDensityMass.QuadraticDefect.exponent_eq_iff_unit_of_two_error
    (D : DyadicBase A κ) (P a g : A) (ν : ℕ)
    (ha : IsDiscreteValuationRing.addVal A a=(ν : ℕ∞))
    (hν : ν<D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1)
    (hunit : IsUnit P) (hdeep : D.uniformizer^(2*D.ramificationIndex) ∣ P-(1-2*a*g)) :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F P)=((D.ramificationIndex+ν : ℕ) : ℕ∞) ↔ IsUnit g := by
  have hr : ((2*D.ramificationIndex : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal A (P-(1-2*a*g)) := by
    rw [← D.uniformizer_irreducible.addVal_pow]
    exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdeep
  have he : P-1=-(2*a*g)+(P-(1-2*a*g)) := by ring
  constructor
  · intro hδ
    by_contra hn
    have hv : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal A g := by
      apply le_of_not_gt
      intro hh
      exact hn (IsDiscreteValuationRing.addVal_eq_zero_iff.mp (ENat.lt_one_iff_eq_zero.mp hh))
    have hm : ((D.ramificationIndex+ν+1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal A (-(2*a*g)) := by
      rw [(IsDiscreteValuationRing.addVal A).map_neg,IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_mul,D.ramification_eq_valuation,ha]
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
        add_le_add_left hv ((D.ramificationIndex : ℕ∞)+(ν : ℕ∞))
    have hh : ((D.ramificationIndex+ν+1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal A (P-1^2) := by
      simp only [one_pow]
      rw [he]
      apply le_trans (le_min hm (le_trans (by exact_mod_cast (show D.ramificationIndex+ν+1≤2*D.ramificationIndex by omega)) hr))
      exact (IsDiscreteValuationRing.addVal A).map_add _ _
    have hd := IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal A (D.uniformizer^(D.ramificationIndex+ν+1)) ≤
        IsDiscreteValuationRing.addVal A (P-1^2) from
          by rwa [D.uniformizer_irreducible.addVal_pow])
    have hb := QuadraticDefect.le_exponent_of_integral_error_unit (F := F) D P
      hunit 1 (D.ramificationIndex+ν+1) hd
    rw [hδ] at hb
    have hb' : D.ramificationIndex+ν+1≤D.ramificationIndex+ν := by exact_mod_cast hb
    omega
  · intro hd
    have hm : IsDiscreteValuationRing.addVal A (-(2*a*g))=
        ((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
      rw [(IsDiscreteValuationRing.addVal A).map_neg,IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_mul,D.ramification_eq_valuation,ha,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hd]
      simp
    have hv : IsDiscreteValuationRing.addVal A (P-1)=
        ((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
      rw [he,(IsDiscreteValuationRing.addVal A).map_add_eq_of_lt_left
        (lt_of_lt_of_le (by rw [hm]; exact_mod_cast (show D.ramificationIndex+ν<2*D.ramificationIndex by omega)) hr),hm]
    have hh := QuadraticDefect.exponent_one_add_of_odd_depth (F := F) D (P-1)
      (D.ramificationIndex+ν) hv (by omega) (by omega)
    simpa only [add_sub_cancel] using hh


/-- The product comparison detects the full all-field defect at e+nu;
values above this threshold, including infinity, are retained. -/
theorem rankFour_defect_eq_iff_unit :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) ↔ IsUnit d := by
  exact QuadraticDefect.exponent_eq_iff_unit_of_two_error (F := F) D L.gram.det a d ν
    ha hν ho (L.rankFour_det_isUnit D a d ρ hg) (L.rankFour_detError_deep D a d ρ hg)

/-- Rank-four even-rank intrinsic radical criterion for the displayed
source Gram, without normal-form existence or best-error certificates. -/
theorem rankFour_residualDimension_odd_iff_defect :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [L.rankFour_defect_eq_iff_unit D a d ρ hg ν ha hν ho,
    L.rankFour_residualDimension D a d ρ hg ν ha hν ho]
  split_ifs with hd
  · constructor
    · intro _; exact hd
    · intro _; exact ⟨1,by decide⟩
  · constructor
    · rintro ⟨k,hk⟩; omega
    · intro hh; exact (hd hh).elim

/-- In the dimension-two case the quotient equivalence preserves the nondegenerate second-plane quadratic form. -/
theorem rankFourResidualEquivTwo_plane (hd : ¬IsUnit d) (z : L.Residual D 0) :
    residuePlaneQuadratic (D.reduction ρ)
      (L.rankFourResidualEquivTwo D a d ρ hg ν ha hν ho hd z) =
        L.residualQuadratic D 0 z := by
  rw [residuePlaneQuadratic_apply]
  exact (L.rankFourResidualEquivTwo_quadratic D a d ρ hg ν ha hν ho hd z).symm

/-- In the dimension-three case the first-plane line is orthogonal to the
same nondegenerate second plane. -/
theorem rankFourResidualEquivThree_plane (hd : IsUnit d) (z : L.Residual D 0) :
    let e := L.rankFourResidualEquivThree D a d ρ hg ν ha hν ho hd
    L.residualQuadratic D 0 z = D.reduction d*(e z 0)^2+
      residuePlaneQuadratic (D.reduction ρ) ![e z 1,e z 2] := by
  dsimp only
  rw [residuePlaneQuadratic_apply]
  have hq := L.rankFourResidualEquivThree_quadratic D a d ρ hg ν ha hν ho hd z
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc] using hq

/-- Both displayed rank-four first-plane corrections preserve the binary contribution, so the second plane still contributes exactly two. -/
theorem rankFour_residualDimension_eq_corrected_binary_add_two
    (P : BasedLattice A F 2) (d₀ : A) (hP : P.gram=!![a,1;1,2*d₀])
    (hc : a*(d-d₀)=2*ρ) : L.residualDimension D 0=P.residualDimension D 0+2 := by
  have he := D.reduction_eq_of_mul_sub_eq_two a d₀ d ρ ν ha hν hc
  have hu : IsUnit d ↔ IsUnit d₀ := by
    have hb : ∀ b : A, D.reduction b≠0 ↔ IsUnit b := by
      intro b
      rw [← IsLocalRing.notMem_maximalIdeal,
        D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
      rfl
    rw [← hb,← hb,he]
  rw [L.rankFour_residualDimension D a d ρ hg ν ha hν ho,
    P.binary_residualDimension D a d₀ hP ν ha hν ho]
  simp only [hu]
  split_ifs <;> rfl

/-- Signed determinant product comparison at the defect threshold,
including the integral first-plane correction and all-field infinity. -/
theorem rankFour_defect_eq_iff_corrected_binary
    (P : BasedLattice A F 2) (d₀ : A) (hP : P.gram=!![a,1;1,2*d₀])
    (hc : a*(d-d₀)=2*ρ) :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F L.gram.det)=((D.ramificationIndex+ν : ℕ) : ℕ∞) ↔
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (-P.gram.det))=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [← L.rankFour_residualDimension_odd_iff_defect D a d ρ hg ν ha hν ho,
    ← P.binary_residualDimension_odd_iff_defect D a d₀ hP ν ha hν ho,
    L.rankFour_residualDimension_eq_corrected_binary_add_two D a d ρ hg ν ha hν ho P d₀ hP hc]
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => omega
    | succ k => exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩; exact ⟨k+1,by omega⟩

end LocalDensityMass.BasedLattice
