import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Basis.Prod

/-! Orthogonal hyperbolic-plane coordinates and residual removal.
Existence of the coordinates is a separate normal-form obligation. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical
open Module
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}

/-- Integral coordinates with the h restriction, not a
residual dimension or classification certificate. -/
structure HyperbolicSplitting (L : BasedLattice A F n) (M : BasedLattice A F (n+2)) where
  coordinates : ((Fin n → A) × (Fin 2 → A)) ≃ₗ[A] (Fin (n+2) → A)
  pairing : ∀ x y, M.h (coordinates x) (coordinates y) =
    L.h x.1 y.1+x.2 0*y.2 1+x.2 1*y.2 0

namespace HyperbolicSplitting
variable {L : BasedLattice A F n} {M : BasedLattice A F (n+2)}
variable (S : L.HyperbolicSplitting M)

/-- Integral basis supplied by the splitting coordinates. -/
def splitBasis : Basis (Fin n ⊕ Fin 2) A (Fin (n+2) → A) :=
  ((Pi.basisFun A (Fin n)).prod (Pi.basisFun A (Fin 2))).map S.coordinates

theorem splitGram : LinearMap.BilinForm.toMatrix S.splitBasis M.h =
    Matrix.fromBlocks L.gram 0 0 !![0,1;1,0] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  change M.h (S.coordinates _) (S.coordinates _) = _
  rw [S.pairing]
  rcases i with i|i <;> rcases j with j|j
  · simp [Pi.basisFun_apply,h]
  · simp [Pi.basisFun_apply]
  · simp [Pi.basisFun_apply]
  · fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]

include S in
/-- Integral change of basis derives the determinant product and unit square. -/
theorem det_square : ∃ u : Aˣ, -L.gram.det = M.gram.det*(u : A)^2 := by
  let b := (Pi.basisFun A (Fin (n+2))).reindex finSumFinEquiv.symm
  let P := LinearMap.toMatrix S.splitBasis b (LinearMap.id : _ →ₗ[A] _)
  have hstd : LinearMap.BilinForm.toMatrix b M.h =
      M.gram.reindex finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    simp only [b,Basis.reindex_apply,Pi.basisFun_apply,Matrix.reindex_apply]
    change M.h (Pi.single (finSumFinEquiv i) 1) (Pi.single (finSumFinEquiv j) 1) =
      M.gram (finSumFinEquiv i) (finSumFinEquiv j)
    exact Matrix.toBilin'_single _ _ _
  have hu : IsUnit P.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    let x := b.equivFun.symm y
    refine ⟨S.splitBasis.equivFun x,?_⟩
    have he := LinearMap.toMatrix_mulVec_repr S.splitBasis b
      (LinearMap.id : _ →ₗ[A] _) x
    change P *ᵥ S.splitBasis.repr x = y
    exact he.trans (b.equivFun.apply_symm_apply y)
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,?_⟩
  have hc := LinearMap.BilinForm.toMatrix_comp b S.splitBasis M.h
    (LinearMap.id : _ →ₗ[A] _) (LinearMap.id : _ →ₗ[A] _)
  have hc' : LinearMap.BilinForm.toMatrix S.splitBasis M.h =
      Pᵀ * LinearMap.BilinForm.toMatrix b M.h * P := hc
  have hd := congrArg Matrix.det hc'
  rw [S.splitGram,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hstd,Matrix.det_reindex_self,← hu] at hd
  calc
    -L.gram.det = (u : A)*M.gram.det*(u : A) := by simpa using hd
    _ = M.gram.det*(u : A)^2 := by ring

include S in
/-- Removing the hyperbolic determinant -1 preserves the signed square class. -/
theorem signedDet_square : ∃ u : Aˣ,
    (-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det =
      ((-1 : F)^((n+2)/2)*(M.gram.map (algebraMap A F)).det)*
        (algebraMap A F (u : A))^2 := by
  obtain ⟨u,hu⟩ := S.det_square
  refine ⟨u,?_⟩
  have hs : (n+2)/2 = n/2+1 := by omega
  have he := congrArg (algebraMap A F) hu
  simp only [map_neg,map_mul,map_pow] at he
  change (-1 : F)^(n/2)*((algebraMap A F).mapMatrix L.gram).det =
    ((-1 : F)^((n+2)/2)*((algebraMap A F).mapMatrix M.gram).det)*_
  rw [← RingHom.map_det,← RingHom.map_det,hs,pow_succ]
  linear_combination (-(-1 : F)^(n/2))*he

include S in
theorem complement_det_isUnit (hM : IsUnit M.gram.det) : IsUnit L.gram.det := by
  obtain ⟨u,hu⟩ := S.det_square
  have ht : IsUnit (-L.gram.det) := hu.symm ▸ hM.mul (u.isUnit.pow 2)
  simpa only [neg_neg] using ht.neg

include S in
/-- Source dual-defined unimodularity descends to the remaining lattice. -/
theorem complement_modular (π : A) (hπ : π ≠ 0) (hM : M.IsModular π 0) :
    L.IsModular π 0 := by
  have hU := hM.factor_isUnit hπ M.gram (by simp)
  have hd := S.complement_det_isUnit ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  exact (ScaledUnimodularGram.ofDetFactorization L.gram hd (by simp)).isModular hπ

include S in
theorem scaleIdeal_top : M.scaleIdeal ⊤ = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have he := M.pairing_mem_scaleIdeal ⊤
    ⟨S.coordinates (0,![1,0]),by simp⟩ ⟨S.coordinates (0,![0,1]),by simp⟩
  change M.h (S.coordinates (0,![1,0])) (S.coordinates (0,![0,1])) ∈ _ at he
  simpa only [S.pairing,map_zero,LinearMap.zero_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,zero_add,add_zero,mul_one,mul_zero] using he


theorem norm (x : (Fin n → A) × (Fin 2 → A)) :
    M.Q (S.coordinates x) = L.Q x.1+2*x.2 0*x.2 1 := by
  change M.h (S.coordinates x) (S.coordinates x) = _
  rw [S.pairing]
  change L.Q x.1+_+_= _
  ring

include S in
/-- Norms in the added plane lie in the existing 2 scale term. -/
theorem normGroup_top (hL : L.scaleIdeal ⊤ = ⊤) :
    M.normGroup ⊤ = L.normGroup ⊤ := by
  ext a
  simp only [mem_normGroup_iff,S.scaleIdeal_top,hL,Submodule.mem_top,true_and]
  constructor
  · rintro ⟨x,b,rfl⟩
    obtain ⟨w,hw⟩ := S.coordinates.surjective x
    refine ⟨⟨w.1,by simp⟩,w.2 0*w.2 1+b,?_⟩
    change M.Q (x : Fin (n+2) → A)+2*b = _
    rw [← hw,S.norm]
    ring
  · rintro ⟨x,b,rfl⟩
    refine ⟨⟨S.coordinates (x,0),by simp⟩,b,?_⟩
    simp [S.norm]

include S in
theorem normIdeal_top (hL : L.scaleIdeal ⊤ = ⊤) :
    M.normIdeal ⊤ = L.normIdeal ⊤ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨w,hw⟩ := S.coordinates.surjective x
    change M.Q (x : Fin (n+2) → A) ∈ _
    rw [← hw,S.norm]
    apply Ideal.add_mem
    · exact L.norm_mem_normIdeal ⊤ ⟨w.1,by simp⟩
    · have ht := L.two_mul_mem_normIdeal ⊤
        (show w.2 0*w.2 1 ∈ L.scaleIdeal ⊤ by rw [hL]; trivial)
      simpa only [mul_assoc] using ht
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have ht := M.norm_mem_normIdeal ⊤ ⟨S.coordinates (x,0),by simp⟩
    simpa [S.norm] using ht

include S in
theorem normGroupCore_top (hL : L.scaleIdeal ⊤ = ⊤) :
    M.normGroupCore ⊤ = L.normGroupCore ⊤ := by
  ext a
  change (∀ r, r*a ∈ M.normGroup ⊤) ↔ (∀ r,r*a ∈ L.normGroup ⊤)
  rw [S.normGroup_top hL]

include S in
theorem weightIdeal_top (π : A) (hL : L.scaleIdeal ⊤ = ⊤) :
    M.weightIdeal ⊤ π = L.weightIdeal ⊤ π := by
  rw [weightIdeal,weightIdeal,S.scaleIdeal_top,hL,S.normGroupCore_top hL]

include S in
/-- Source unimodularity supplies the scale condition used by invariant removal. -/
theorem invariants_of_modular (π : A) (hπ : π ≠ 0) (hM : M.IsModular π 0) :
    M.normGroup ⊤ = L.normGroup ⊤ ∧ M.normIdeal ⊤ = L.normIdeal ⊤ ∧
      M.weightIdeal ⊤ π = L.weightIdeal ⊤ π := by
  have hL := S.complement_modular π hπ hM
  have hs : L.scaleIdeal ⊤ = ⊤ := by
    simpa only [pow_zero,Ideal.span_singleton_one] using hL.scaleIdeal_eq hπ
  exact ⟨S.normGroup_top hs,S.normIdeal_top hs,S.weightIdeal_top π hs⟩

theorem normLattice_zero_mem (π : A) (x : (Fin n → A) × (Fin 2 → A)) :
    S.coordinates x ∈ M.normLattice π 0 ↔ x.1 ∈ L.normLattice π 0 := by
  change ((∀ y, π^0 ∣ M.h (S.coordinates x) y) ∧ 2*π^0 ∣ M.Q (S.coordinates x)) ↔
    ((∀ y, π^0 ∣ L.h x.1 y) ∧ 2*π^0 ∣ L.Q x.1)
  simp only [pow_zero,mul_one,one_dvd,forall_const,true_and,S.norm]
  constructor
  · intro hx
    have ht : (2 : A) ∣ 2*x.2 0*x.2 1 := ⟨x.2 0*x.2 1,by ring⟩
    simpa using dvd_sub hx ht
  · intro hx
    exact dvd_add hx (dvd_mul_of_dvd_left (dvd_mul_right 2 (x.2 0)) (x.2 1))

/-- Literal B_0 coordinates; the hyperbolic norm is always divisible by two. -/
def normEquiv (π : A) :
    (L.normLattice π 0 × (Fin 2 → A)) ≃ₗ[A] M.normLattice π 0 where
  toFun x := ⟨S.coordinates (x.1,x.2),(S.normLattice_zero_mem π _).mpr x.1.property⟩
  invFun x := ⟨⟨(S.coordinates.symm x).1,(S.normLattice_zero_mem π _).mp
      (by rw [S.coordinates.apply_symm_apply]; exact x.property)⟩,(S.coordinates.symm x).2⟩
  left_inv x := by
    change (⟨(S.coordinates.symm (S.coordinates (x.1,x.2))).1,_⟩,
      (S.coordinates.symm (S.coordinates (x.1,x.2))).2) = x
    simp only [S.coordinates.symm_apply_apply]
  right_inv x := by apply Subtype.ext; exact S.coordinates.apply_symm_apply x
  map_add' x y := by apply Subtype.ext; exact S.coordinates.map_add (x.1,x.2) (y.1,y.2)
  map_smul' a x := by apply Subtype.ext; exact S.coordinates.map_smul a (x.1,x.2)

variable [CharZero A]

theorem integralQValue (π : A) (x : L.normLattice π 0 × (Fin 2 → A)) :
    M.integralQValue π 0 (S.normEquiv π x) = L.integralQValue π 0 x.1+x.2 0*x.2 1 := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : A) ≠ 0)
  have hM := M.integralQValue_spec π 0 (S.normEquiv π x)
  have hL := L.integralQValue_spec π 0 x.1
  simp only [pow_zero,mul_one] at hM hL
  rw [hM]
  change M.Q (S.coordinates (x.1,x.2)) = _
  rw [S.norm]
  linear_combination -hL

variable {κ : Type*} [IsDiscreteValuationRing A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

theorem reducedQuadratic (x : L.normLattice D.uniformizer 0 × (Fin 2 → A)) :
    M.reducedIntegralQuadratic D 0 (S.normEquiv D.uniformizer x) =
      L.reducedIntegralQuadratic D 0 x.1+D.reduction (x.2 0)*D.reduction (x.2 1) := by
  change D.reduction (M.integralQValue _ _ _) = _
  rw [S.integralQValue,map_add,map_mul]
  rfl

theorem reducedPolar (x y : L.normLattice D.uniformizer 0 × (Fin 2 → A)) :
    QuadraticMap.polar (M.reducedIntegralQuadratic D 0)
      (S.normEquiv D.uniformizer x) (S.normEquiv D.uniformizer y) =
    QuadraticMap.polar (L.reducedIntegralQuadratic D 0) x.1 y.1+
      D.reduction (x.2 0)*D.reduction (y.2 1)+D.reduction (x.2 1)*D.reduction (y.2 0) := by
  unfold QuadraticMap.polar
  rw [← (S.normEquiv D.uniformizer).map_add,S.reducedQuadratic D (x+y),
    S.reducedQuadratic D x,S.reducedQuadratic D y]
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
  ring

/-- Basis tests in the added plane exclude quadratic-value cancellation. -/
theorem quadraticKernel (x : L.normLattice D.uniformizer 0 × (Fin 2 → A)) :
    S.normEquiv D.uniformizer x ∈ M.quadraticKernel D 0 ↔
      x.1 ∈ L.quadraticKernel D 0 ∧ ∀ j, D.reduction (x.2 j)=0 := by
  constructor
  · intro hx
    have hz := hx.2 (S.normEquiv D.uniformizer (0,![0,1]))
    have ht := hx.2 (S.normEquiv D.uniformizer (0,![1,0]))
    rw [S.reducedPolar] at hz ht
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,map_one,
      QuadraticMap.polar_zero_right,zero_add,add_zero,mul_one,mul_zero] at hz ht
    refine ⟨⟨?_,?_⟩,?_⟩
    · have hq := hx.1
      rw [S.reducedQuadratic,hz,zero_mul,add_zero] at hq
      exact hq
    · intro y
      have hp := hx.2 (S.normEquiv D.uniformizer (y,0))
      simpa only [S.reducedPolar,Pi.zero_apply,map_zero,mul_zero,add_zero] using hp
    · intro j; fin_cases j <;> assumption
  · rintro ⟨hx,ht⟩
    refine ⟨?_,?_⟩
    · rw [S.reducedQuadratic,hx.1,ht 0,zero_mul,add_zero]
    · intro y
      obtain ⟨w,rfl⟩ := (S.normEquiv D.uniformizer).surjective y
      rw [S.reducedPolar,hx.2,ht 0,ht 1,zero_mul,zero_mul,add_zero,add_zero]

/-- The residue reduction into the remaining quotient and plane. -/
def coordinatesReduced :
    letI := L.residualModule D 0
    letI := Module.compHom (L.Residual D 0 × (Fin 2 → κ)) D.reduction
    M.normLattice D.uniformizer 0 →ₗ[A] (L.Residual D 0 × (Fin 2 → κ)) := by
  letI := L.residualModule D 0
  letI := Module.compHom (L.Residual D 0 × (Fin 2 → κ)) D.reduction
  let f := (S.normEquiv D.uniformizer).symm
  exact {
    toFun := fun x => (Submodule.Quotient.mk (f x).1,fun j => D.reduction ((f x).2 j))
    map_add' := by
      intro x y
      apply Prod.ext
      · change Submodule.Quotient.mk (f (x+y)).1 = _
        rw [f.map_add]; rfl
      · funext j
        change D.reduction ((f (x+y)).2 j) = _
        rw [f.map_add]; exact map_add D.reduction _ _
    map_smul' := by
      intro a x
      apply Prod.ext
      · change Submodule.Quotient.mk (f (a • x)).1 =
          D.reduction a • Submodule.Quotient.mk (f x).1
        rw [f.map_smul]
        change (Submodule.Quotient.mk (a • (f x).1) : L.Residual D 0) =
          D.reduction a • (Submodule.Quotient.mk (f x).1 : L.Residual D 0)
        rw [Submodule.Quotient.mk_smul]
        exact (ResidueScalars.module_map_smul D.reduction D.reduction_surjective
          (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
            (L.quadraticKernel D 0)
            (fun x => L.piMultiple_le_quadraticKernel D 0 (L.pi_smul_mem D 0 x))) a _).symm
      · funext j
        change D.reduction ((f (a • x)).2 j) = D.reduction a * _
        rw [f.map_smul]; exact map_mul D.reduction _ _ }

@[simp] theorem coordinatesReduced_normEquiv
    (x : L.normLattice D.uniformizer 0 × (Fin 2 → A)) :
    S.coordinatesReduced D (S.normEquiv D.uniformizer x) =
      (Submodule.Quotient.mk x.1,fun j => D.reduction (x.2 j)) := by
  change (Submodule.Quotient.mk ((S.normEquiv D.uniformizer).symm
      (S.normEquiv D.uniformizer x)).1,
      fun j => D.reduction (((S.normEquiv D.uniformizer).symm
        (S.normEquiv D.uniformizer x)).2 j)) = _
  rw [(S.normEquiv D.uniformizer).symm_apply_apply]

theorem coordinatesReduced_surjective : Function.Surjective (S.coordinatesReduced D) := by
  intro y
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D 0) y.1
  choose t ht using fun j => D.reduction_surjective (y.2 j)
  refine ⟨S.normEquiv D.uniformizer (x,t),?_⟩
  rw [S.coordinatesReduced_normEquiv]
  exact Prod.ext hx (funext ht)

theorem coordinatesReduced_kernel (x : M.normLattice D.uniformizer 0) :
    S.coordinatesReduced D x=0 ↔ x ∈ M.quadraticKernel D 0 := by
  obtain ⟨w,rfl⟩ := (S.normEquiv D.uniformizer).surjective x
  rw [S.coordinatesReduced_normEquiv,S.quadraticKernel]
  simp only [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,funext_iff,Pi.zero_apply]

/-- Exact kernel and residue lifts give the residue equivalence. -/
def residualEquiv :
    letI := L.residualModule D 0
    letI := M.residualModule D 0
    M.Residual D 0 ≃ₗ[κ] (L.Residual D 0 × (Fin 2 → κ)) := by
  letI := L.residualModule D 0
  exact M.residualTargetEquiv D (S.coordinatesReduced D)
    (S.coordinatesReduced_surjective D) (S.coordinatesReduced_kernel D)

@[simp] theorem residualEquiv_mk
    (x : L.normLattice D.uniformizer 0 × (Fin 2 → A)) :
    S.residualEquiv D (Submodule.Quotient.mk (S.normEquiv D.uniformizer x)) =
      (Submodule.Quotient.mk x.1,fun j => D.reduction (x.2 j)) :=
  S.coordinatesReduced_normEquiv D x

/-- Literal normalized quadratic transport, retaining a possibly degenerate
polar on the remaining residual space. -/
theorem residualEquiv_quadratic (z : M.Residual D 0) :
    M.residualQuadratic D 0 z =
      L.residualQuadratic D 0 (S.residualEquiv D z).1+
        (S.residualEquiv D z).2 0*(S.residualEquiv D z).2 1 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (M.quadraticKernel D 0) z
  obtain ⟨w,rfl⟩ := (S.normEquiv D.uniformizer).surjective x
  rw [S.residualEquiv_mk]
  exact S.reducedQuadratic D w

/-- Hyperbolic residue quadratic, whose polar is zt'+tz'. -/
def hyperbolicQuadratic : QuadraticForm κ (Fin 2 → κ) :=
  (Matrix.toBilin' !![0,1;0,0]).toQuadraticMap

omit [Fintype κ] [CharP κ 2] in
@[simp] theorem hyperbolicQuadratic_apply (x : Fin 2 → κ) :
    hyperbolicQuadratic x = x 0*x 1 := by
  simp [hyperbolicQuadratic,LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toBilin'_apply,Fin.sum_univ_two]

omit [Fintype κ] [CharP κ 2] in
theorem hyperbolicQuadratic_polar (x y : Fin 2 → κ) :
    QuadraticMap.polar (hyperbolicQuadratic (κ := κ)) x y = x 0*y 1+x 1*y 0 := by
  unfold QuadraticMap.polar
  simp only [hyperbolicQuadratic_apply,Pi.add_apply]
  ring

omit [Fintype κ] [CharP κ 2] in
theorem hyperbolicQuadratic_nondegenerate :
    (hyperbolicQuadratic (κ := κ)).polarBilin.Nondegenerate := by
  have hleft : (hyperbolicQuadratic (κ := κ)).polarBilin.SeparatingLeft := by
    intro x hx
    have hz := hx ![0,1]
    have ht := hx ![1,0]
    change QuadraticMap.polar hyperbolicQuadratic x ![0,1] = 0 at hz
    change QuadraticMap.polar hyperbolicQuadratic x ![1,0] = 0 at ht
    rw [hyperbolicQuadratic_polar] at hz ht
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,add_zero,zero_add] at hz ht
    ext j; fin_cases j <;> assumption
  constructor
  · exact hleft
  · intro x hx
    apply hleft x
    intro y
    change QuadraticMap.polar hyperbolicQuadratic x y = 0
    rw [QuadraticMap.polar_comm]
    exact hx y

/-- The residue equivalence is a quadratic isometry to a hyperbolic product. -/
def residualIsometry :
    letI := L.residualModule D 0
    letI := M.residualModule D 0
    (M.residualQuadratic D 0).IsometryEquiv
      ((L.residualQuadratic D 0).prod (hyperbolicQuadratic (κ := κ))) := by
  letI := L.residualModule D 0
  letI := M.residualModule D 0
  exact { toLinearEquiv := S.residualEquiv D
          map_app' := fun z => by
            rw [QuadraticMap.prod_apply,hyperbolicQuadratic_apply]
            exact (S.residualEquiv_quadratic D z).symm }

include S in
/-- Removing a source hyperbolic summand preserves both natural exponents. -/
theorem canonicalExponents (hM : M.IsModular D.uniformizer 0) :
    M.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible 0 ∧
    M.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 =
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible 0 := by
  have hL := S.complement_modular D.uniformizer D.uniformizer_irreducible.ne_zero hM
  have he := S.invariants_of_modular D.uniformizer D.uniformizer_irreducible.ne_zero hM
  unfold canonicalNormExponent canonicalWeightExponent normExponent weightExponent
  rw [(hM.presentation D.uniformizer_irreducible.ne_zero).pairingLattice_eq_top (le_refl 0),
    (hL.presentation D.uniformizer_irreducible.ne_zero).pairingLattice_eq_top (le_refl 0),
    he.2.1,he.2.2]
  exact ⟨rfl,rfl⟩

include S in
theorem residualDimension : M.residualDimension D 0 = L.residualDimension D 0+2 := by
  letI := L.residualModule D 0
  letI := M.residualModule D 0
  letI := L.residual_finiteDimensional D 0
  have he := (S.residualEquiv D).finrank_eq
  change Module.finrank κ (M.Residual D 0) = Module.finrank κ (L.Residual D 0)+2
  simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self,mul_one]
    using he

include S in
/-- All-field normalized defect comparison keeps the square/infinity case. -/
theorem signedDet_defect :
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det) =
    QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
      ((-1 : F)^((n+2)/2)*(M.gram.map (algebraMap A F)).det) := by
  obtain ⟨u,hu⟩ := S.signedDet_square
  rw [hu]
  exact QuadraticDefect.exponent_square_mul D.uniformizer D.uniformizer_irreducible _ _
    (by simpa only [map_zero] using (IsFractionRing.injective A F).ne u.ne_zero)

include S in
theorem residualDimension_odd :
    Odd (M.residualDimension D 0) ↔ Odd (L.residualDimension D 0) := by
  rw [S.residualDimension D,Nat.odd_add]
  simp

include S in
/-- One removal preserves exactly the source even-rank parity criterion. -/
theorem odd_iff_defect_transport (ν : ℕ) :
    (Odd (M.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^((n+2)/2)*(M.gram.map (algebraMap A F)).det) = ↑(D.ramificationIndex+ν)) ↔
    (Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        ((-1 : F)^(n/2)*(L.gram.map (algebraMap A F)).det) = ↑(D.ramificationIndex+ν)) := by
  rw [S.residualDimension_odd D,← S.signedDet_defect D]

end HyperbolicSplitting
end LocalDensityMass.BasedLattice
