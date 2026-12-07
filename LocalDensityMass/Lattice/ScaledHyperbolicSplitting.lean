import LocalDensityMass.Lattice.HyperbolicRemoval
import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport

/-! The scaled hyperbolic summand and the first assertion of
lem:beta-hyperbolic-extension. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix Classical BigOperators
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (D : DyadicBase A κ)
local notation "π" => D.uniformizer

/-- Integral pairing coordinates for L perpendicular H_s. -/
structure ScaledHyperbolicSplitting (s : ℕ) (L : BasedLattice A F n)
    (M : BasedLattice A F (n+2)) where
  coordinates : ((Fin n → A) × (Fin 2 → A)) ≃ₗ[A] (Fin (n+2) → A)
  pairing : ∀ x y, M.h (coordinates x) (coordinates y) =
    L.h x.1 y.1 + D.uniformizer^s * (x.2 0*y.2 1+x.2 1*y.2 0)

private def sumCoordinates : ((Fin n → A) × (Fin 2 → A)) ≃ₗ[A] (Fin (n+2) → A) where
  toFun x j := Sum.elim x.1 x.2 (finSumFinEquiv.symm j)
  invFun y := (fun a => y (finSumFinEquiv (Sum.inl a)),
    fun b => y (finSumFinEquiv (Sum.inr b)))
  left_inv x := by apply Prod.ext <;> funext j <;> simp
  right_inv y := by
    funext j
    change Sum.elim (fun a => y (finSumFinEquiv (Sum.inl a)))
      (fun b => y (finSumFinEquiv (Sum.inr b))) (finSumFinEquiv.symm j) = y j
    have h := finSumFinEquiv.apply_symm_apply j
    generalize hz : finSumFinEquiv.symm j = z at h ⊢
    rw [← h]
    cases z <;> rfl
  map_add' x y := by
    funext j
    rcases h : finSumFinEquiv.symm j with a|b <;> simp [h]
  map_smul' a x := by
    funext j
    rcases h : finSumFinEquiv.symm j with j|j <;> simp [h]

private def scaledSumGram (L : BasedLattice A F n) (s : ℕ) :
    Matrix (Fin (n+2)) (Fin (n+2)) A :=
  (Matrix.fromBlocks L.gram 0 0 !![0,π^s;π^s,0]).reindex finSumFinEquiv finSumFinEquiv

private theorem scaledSumGram_pairing (L : BasedLattice A F n) (s : ℕ)
    (x y : (Fin n → A) × (Fin 2 → A)) :
    (scaledSumGram D L s).toBilin' (sumCoordinates x) (sumCoordinates y) =
      L.h x.1 y.1+π^s*(x.2 0*y.2 1+x.2 1*y.2 0) := by
  rw [Matrix.toBilin'_apply]
  let G := Matrix.fromBlocks L.gram 0 0 !![0,π^s;π^s,0]
  have he : (∑ a, ∑ b, sumCoordinates x a * scaledSumGram D L s a b * sumCoordinates y b) =
      ∑ a : Fin n ⊕ Fin 2, ∑ b : Fin n ⊕ Fin 2,
        Sum.elim x.1 x.2 a * G a b * Sum.elim y.1 y.2 b := by
    apply Fintype.sum_equiv finSumFinEquiv.symm
    intro a
    apply Fintype.sum_equiv finSumFinEquiv.symm
    intro b
    rfl
  rw [he]
  simp [G, Fintype.sum_sum_type, Matrix.fromBlocks, Fin.sum_univ_two, h,
    Matrix.toBilin'_apply] <;> ring

/-- The concrete block Gram, reindexed by the standard sum equivalence. -/
def scaledHyperbolicSum (L : BasedLattice A F n) (s : ℕ) : BasedLattice A F (n+2) where
  rank_pos := by omega
  gram := scaledSumGram D L s
  gram_symmetric := by
    apply Matrix.IsSymm.reindex
    apply Matrix.IsSymm.fromBlocks L.gram_symmetric (by simp)
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  generic_det_ne_zero := by
    have hL : L.gram.det ≠ 0 := by
      intro hz
      apply L.generic_det_ne_zero
      change ((algebraMap A F).mapMatrix L.gram).det = 0
      rw [← RingHom.map_det, hz, map_zero]
    have hd : (scaledSumGram D L s).det ≠ 0 := by
      rw [scaledSumGram, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_fin_two]
      simpa using mul_ne_zero hL (neg_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero s D.uniformizer_irreducible.ne_zero)
          (pow_ne_zero s D.uniformizer_irreducible.ne_zero)))
    change ((algebraMap A F).mapMatrix (scaledSumGram D L s)).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    exact hd ((IsFractionRing.injective A F) (by simpa only [map_zero] using hz))

/-- The concrete sum has the required integral coordinates. -/
def scaledHyperbolicSum_splitting (L : BasedLattice A F n) (s : ℕ) :
    ScaledHyperbolicSplitting D s L (scaledHyperbolicSum D L s) where
  coordinates := sumCoordinates
  pairing := scaledSumGram_pairing D L s

namespace ScaledHyperbolicSplitting
variable {D} {s : ℕ} {L : BasedLattice A F n} {M : BasedLattice A F (n+2)}
variable (S : ScaledHyperbolicSplitting D s L M)

private theorem norm (x : (Fin n → A) × (Fin 2 → A)) :
    M.Q (S.coordinates x) = L.Q x.1+2*π^s*x.2 0*x.2 1 := by
  change M.h (S.coordinates x) (S.coordinates x) = _
  rw [S.pairing]
  change L.Q x.1+_ = _
  ring

include S in
private theorem scale_divisibility (i : ℕ) (a : A) :
    π^i ∣ π^s*a ↔ π^(i-s) ∣ a := by
  by_cases h : i ≤ s
  · simp only [Nat.sub_eq_zero_of_le h, pow_zero, one_dvd, iff_true]
    exact dvd_mul_of_dvd_left (pow_dvd_pow π h) a
  · have hsi : s ≤ i := by omega
    have hp : π^s ≠ 0 := pow_ne_zero s D.uniformizer_irreducible.ne_zero
    rw [show π^i = π^s*π^(i-s) by rw [← pow_add, Nat.add_sub_of_le hsi]]
    exact mul_dvd_mul_iff_left hp

/-- Literal A_i coordinates, including the vacuous plane conditions for i<=s. -/
theorem pairingLattice_mem (i : ℕ) (x : (Fin n → A) × (Fin 2 → A)) :
    S.coordinates x ∈ M.pairingLattice π i ↔
      x.1 ∈ L.pairingLattice π i ∧ π^(i-s) ∣ x.2 0 ∧ π^(i-s) ∣ x.2 1 := by
  constructor
  · intro hx
    have hL : x.1 ∈ L.pairingLattice π i := by
      intro y
      simpa [S.pairing] using hx (S.coordinates (y,0))
    have h0 : π^i ∣ π^s*x.2 0 := by
      simpa [S.pairing] using hx (S.coordinates (0,![0,1]))
    have h1 : π^i ∣ π^s*x.2 1 := by
      simpa [S.pairing] using hx (S.coordinates (0,![1,0]))
    exact ⟨hL,(S.scale_divisibility i _).mp h0,(S.scale_divisibility i _).mp h1⟩
  · rintro ⟨hx,h0,h1⟩ y
    obtain ⟨z,rfl⟩ := S.coordinates.surjective y
    rw [S.pairing, mul_add]
    exact dvd_add (hx z.1) (dvd_add
      (by simpa only [mul_assoc] using dvd_mul_of_dvd_left ((S.scale_divisibility i _).mpr h0) (z.2 1))
      (by simpa only [mul_assoc] using dvd_mul_of_dvd_left ((S.scale_divisibility i _).mpr h1) (z.2 0)))

include S in
private theorem plane_norm_dvd (i : ℕ) (x : Fin 2 → A)
    (h0 : π^(i-s) ∣ x 0) (h1 : π^(i-s) ∣ x 1) :
    2*π^i ∣ 2*π^s*x 0*x 1 := by
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  have hi : i ≤ s+2*(i-s) := by omega
  have hp := pow_dvd_pow π hi
  have he : π^(s+2*(i-s)) = π^s*π^(i-s)*π^(i-s) := by
    rw [pow_add,show 2*(i-s) = (i-s)+(i-s) by omega,pow_add]
    ring
  rw [he] at hp
  rw [ha,hb]
  convert dvd_mul_of_dvd_left (mul_dvd_mul_left (2 : A) hp) (a*b) using 1 <;> ring

/-- Literal B_i coordinates; the added norm lies in the same 2*pi^i ideal. -/
theorem normLattice_mem (i : ℕ) (x : (Fin n → A) × (Fin 2 → A)) :
    S.coordinates x ∈ M.normLattice π i ↔
      x.1 ∈ L.normLattice π i ∧ π^(i-s) ∣ x.2 0 ∧ π^(i-s) ∣ x.2 1 := by
  change (_ ∧ _) ↔ ((_ ∧ _) ∧ _ ∧ _)
  rw [S.pairingLattice_mem,S.norm]
  constructor
  · rintro ⟨⟨hx,h0,h1⟩,hq⟩
    have hnorm : 2*π^i ∣ L.Q x.1 := by
      convert dvd_sub hq (S.plane_norm_dvd i x.2 h0 h1) using 1 <;> ring
    exact ⟨⟨hx,hnorm⟩,h0,h1⟩
  · rintro ⟨⟨hx,hq⟩,h0,h1⟩
    exact ⟨⟨hx,h0,h1⟩,dvd_add hq (S.plane_norm_dvd i x.2 h0 h1)⟩

private def normMap (i : ℕ) :
    (L.normLattice π i × (Fin 2 → A)) →ₗ[A] M.normLattice π i where
  toFun x := ⟨S.coordinates (x.1,π^(i-s) • x.2),
    (S.normLattice_mem i _).mpr ⟨x.1.property,
      ⟨x.2 0,by simp [Pi.smul_apply,smul_eq_mul]⟩,
      ⟨x.2 1,by simp [Pi.smul_apply,smul_eq_mul]⟩⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change S.coordinates ((x.1 : Fin n → A)+(y.1 : Fin n → A),π^(i-s) • (x.2+y.2)) =
      S.coordinates ((x.1 : Fin n → A),π^(i-s) • x.2)+
        S.coordinates ((y.1 : Fin n → A),π^(i-s) • y.2)
    rw [smul_add,← S.coordinates.map_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    change S.coordinates (a • (x.1 : Fin n → A),π^(i-s) • (a • x.2)) =
      a • S.coordinates ((x.1 : Fin n → A),π^(i-s) • x.2)
    rw [smul_comm (π^(i-s)) a x.2,← S.coordinates.map_smul]
    rfl

private theorem normMap_bijective (i : ℕ) : Function.Bijective (S.normMap i) := by
  constructor
  · intro x y h
    have he : ((x.1 : Fin n → A),π^(i-s) • x.2) =
        ((y.1 : Fin n → A),π^(i-s) • y.2) :=
      S.coordinates.injective (congrArg Subtype.val h)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst he)
    · funext j
      apply mul_left_cancel₀ (pow_ne_zero (i-s) D.uniformizer_irreducible.ne_zero)
      have hj := congrArg (fun z : (Fin n → A) × (Fin 2 → A) => z.2 j) he
      exact hj
  · intro y
    let x := S.coordinates.symm (y : Fin (n+2) → A)
    have hx := (S.normLattice_mem i x).mp
      (by rw [S.coordinates.apply_symm_apply]; exact y.property)
    obtain ⟨a,ha⟩ := hx.2.1
    obtain ⟨b,hb⟩ := hx.2.2
    refine ⟨(⟨x.1,hx.1⟩,![a,b]),?_⟩
    apply Subtype.ext
    change S.coordinates (x.1,π^(i-s) • ![a,b]) = y
    have hv : π^(i-s) • ![a,b] = x.2 := by
      funext j
      fin_cases j
      · change π^(i-s)*a = x.2 0
        exact ha.symm
      · change π^(i-s)*b = x.2 1
        exact hb.symm
    rw [hv]
    exact S.coordinates.apply_symm_apply y

/-- Coordinates on the norm lattice with the added plane scaled by `π^(i-s)`. -/
def normEquiv (i : ℕ) :
    (L.normLattice π i × (Fin 2 → A)) ≃ₗ[A] M.normLattice π i :=
  LinearEquiv.ofBijective (S.normMap i) (S.normMap_bijective i)

theorem normEquiv_coe (i : ℕ) (x : L.normLattice π i × (Fin 2 → A)) :
    (S.normEquiv i x : Fin (n+2) → A) = S.coordinates (x.1, π^(i-s) • x.2) := rfl

private theorem integralQValue (i : ℕ) (x : L.normLattice π i × (Fin 2 → A)) :
    M.integralQValue π i (S.normEquiv i x) =
      L.integralQValue π i x.1+π^((s-i)+(i-s))*x.2 0*x.2 1 := by
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : A) ≠ 0)
    (pow_ne_zero i D.uniformizer_irreducible.ne_zero))
  have hM := M.integralQValue_spec π i (S.normEquiv i x)
  have hL := L.integralQValue_spec π i x.1
  rw [hM]
  change M.Q (S.coordinates ((x.1 : Fin n → A),π^(i-s) • x.2)) = _
  rw [S.norm]
  simp only [Pi.smul_apply,smul_eq_mul]
  have hp : π^s*π^(i-s)*π^(i-s) = π^i*π^((s-i)+(i-s)) := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  linear_combination -hL + 2*x.2 0*x.2 1*hp

include S in
private theorem reduction_factor (i : ℕ) :
    D.reduction (π^((s-i)+(i-s))) = if i=s then 1 else 0 := by
  by_cases hi : i=s
  · subst i
    simp
  · have hp : (s-i)+(i-s) ≠ 0 := by omega
    rw [if_neg hi,map_pow,D.reduction_uniformizer]
    exact zero_pow hp

private theorem reducedQuadratic (i : ℕ) (x : L.normLattice π i × (Fin 2 → A)) :
    M.reducedIntegralQuadratic D i (S.normEquiv i x) =
      L.reducedIntegralQuadratic D i x.1+
        (if i=s then (1 : κ) else 0)*D.reduction (x.2 0)*D.reduction (x.2 1) := by
  change D.reduction (M.integralQValue π i (S.normEquiv i x)) = _
  rw [S.integralQValue,map_add,map_mul,map_mul,S.reduction_factor]
  rfl

private theorem reducedPolar (i : ℕ) (x y : L.normLattice π i × (Fin 2 → A)) :
    QuadraticMap.polar (M.reducedIntegralQuadratic D i) (S.normEquiv i x) (S.normEquiv i y) =
      QuadraticMap.polar (L.reducedIntegralQuadratic D i) x.1 y.1+
        (if i=s then (1 : κ) else 0)*
          (D.reduction (x.2 0)*D.reduction (y.2 1)+D.reduction (x.2 1)*D.reduction (y.2 0)) := by
  unfold QuadraticMap.polar
  rw [← (S.normEquiv i).map_add,S.reducedQuadratic i (x+y),
    S.reducedQuadratic i x,S.reducedQuadratic i y]
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
  ring

private theorem kernel_at (x : L.normLattice π s × (Fin 2 → A)) :
    S.normEquiv s x ∈ M.quadraticKernel D s ↔
      x.1 ∈ L.quadraticKernel D s ∧ ∀ j, D.reduction (x.2 j)=0 := by
  constructor
  · intro hx
    have hz := hx.2 (S.normEquiv s (0,![0,1]))
    have ht := hx.2 (S.normEquiv s (0,![1,0]))
    rw [S.reducedPolar] at hz ht
    simp at hz ht
    refine ⟨⟨?_,?_⟩,?_⟩
    · have hq := hx.1
      rw [S.reducedQuadratic] at hq
      simpa [hz] using hq
    · intro y
      have hp := hx.2 (S.normEquiv s (y,0))
      simpa only [S.reducedPolar,Pi.zero_apply,map_zero,mul_zero,add_zero] using hp
    · intro j
      fin_cases j <;> assumption
  · rintro ⟨hx,ht⟩
    refine ⟨?_,?_⟩
    · rw [S.reducedQuadratic,hx.1,ht 0,mul_zero,zero_mul,add_zero]
    · intro y
      obtain ⟨w,rfl⟩ := (S.normEquiv s).surjective y
      rw [S.reducedPolar,hx.2,ht 0,ht 1]
      simp

private theorem kernel_off (i : ℕ) (hi : i ≠ s)
    (x : L.normLattice π i × (Fin 2 → A)) :
    S.normEquiv i x ∈ M.quadraticKernel D i ↔ x.1 ∈ L.quadraticKernel D i := by
  constructor
  · intro hx
    constructor
    · have hq := hx.1
      simpa only [S.reducedQuadratic,if_neg hi,zero_mul,add_zero] using hq
    · intro y
      have hp := hx.2 (S.normEquiv i (y,0))
      simpa only [S.reducedPolar,if_neg hi,zero_mul,add_zero] using hp
  · intro hx
    constructor
    · simpa only [S.reducedQuadratic,if_neg hi,zero_mul,add_zero] using hx.1
    · intro y
      obtain ⟨w,rfl⟩ := (S.normEquiv i).surjective y
      simpa only [S.reducedPolar,if_neg hi,zero_mul,add_zero] using hx.2 w.1

/-- The same quotient construction as residualTargetEquiv, with its fixed 0
index generalized privately. No residue or kernel certificate is a public premise. -/
private def targetEquivAt {m : ℕ} (N : BasedLattice A F m) (E : DyadicBase A κ)
    (i : ℕ) {W : Type*} [AddCommGroup W] [Module κ W]
    (f : letI := Module.compHom W E.reduction; N.normLattice E.uniformizer i →ₗ[A] W)
    (hf : Function.Surjective f)
    (hk : ∀ x, f x=0 ↔ x ∈ N.quadraticKernel E i) :
    letI := N.residualModule E i; N.Residual E i ≃ₗ[κ] W := by
  letI := N.residualModule E i
  letI := Module.compHom W E.reduction
  let q := (N.quadraticKernel E i).liftQ f (fun x hx => (hk x).mpr hx)
  let g : N.Residual E i →ₗ[κ] W := {
    toFun := q
    map_add' := q.map_add
    map_smul' := by
      intro a z
      obtain ⟨b,rfl⟩ := E.reduction_surjective a
      rw [show E.reduction b • z = b • z from ResidueScalars.module_map_smul
        E.reduction E.reduction_surjective
          (ResidueScalars.quotient_kernel_annihilates E.reduction E.uniformizer E.reduction_kernel
            (N.quadraticKernel E i)
            (fun x => N.piMultiple_le_quadraticKernel E i (N.pi_smul_mem E i x))) b z]
      exact q.map_smul b z }
  apply LinearEquiv.ofBijective g
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (N.quadraticKernel E i) z
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((hk x).mp hz)
  · intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨Submodule.Quotient.mk x,hx⟩

private def coordinatesReduced (i : ℕ) :
    letI := L.residualModule D i
    letI := Module.compHom (L.Residual D i × (Fin 2 → κ)) D.reduction
    M.normLattice π i →ₗ[A] (L.Residual D i × (Fin 2 → κ)) := by
  letI := L.residualModule D i
  letI := Module.compHom (L.Residual D i × (Fin 2 → κ)) D.reduction
  let f := (S.normEquiv i).symm
  exact {
    toFun := fun x => (Submodule.Quotient.mk (f x).1,fun j => D.reduction ((f x).2 j))
    map_add' := by
      intro x y
      apply Prod.ext
      · change Submodule.Quotient.mk (f (x+y)).1 = _
        rw [f.map_add]
        rfl
      · funext j
        change D.reduction ((f (x+y)).2 j) = _
        rw [f.map_add]
        exact map_add D.reduction _ _
    map_smul' := by
      intro a x
      apply Prod.ext
      · change Submodule.Quotient.mk (f (a • x)).1 =
          D.reduction a • Submodule.Quotient.mk (f x).1
        rw [f.map_smul]
        change (Submodule.Quotient.mk (a • (f x).1) : L.Residual D i) =
          D.reduction a • (Submodule.Quotient.mk (f x).1 : L.Residual D i)
        rw [Submodule.Quotient.mk_smul]
        exact (ResidueScalars.module_map_smul D.reduction D.reduction_surjective
          (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
            (L.quadraticKernel D i)
            (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x))) a _).symm
      · funext j
        change D.reduction ((f (a • x)).2 j) = D.reduction a * _
        rw [f.map_smul]
        exact map_mul D.reduction _ _ }

private theorem coordinatesReduced_apply (i : ℕ)
    (x : L.normLattice π i × (Fin 2 → A)) :
    S.coordinatesReduced i (S.normEquiv i x) =
      (Submodule.Quotient.mk x.1,fun j => D.reduction (x.2 j)) := by
  change (Submodule.Quotient.mk ((S.normEquiv i).symm (S.normEquiv i x)).1,
    fun j => D.reduction (((S.normEquiv i).symm (S.normEquiv i x)).2 j)) = _
  rw [(S.normEquiv i).symm_apply_apply]

private theorem coordinatesReduced_surjective (i : ℕ) :
    Function.Surjective (S.coordinatesReduced i) := by
  intro y
  obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective (L.quadraticKernel D i) y.1
  choose t ht using fun j => D.reduction_surjective (y.2 j)
  refine ⟨S.normEquiv i (x,t),?_⟩
  rw [S.coordinatesReduced_apply]
  exact Prod.ext hx (funext ht)

private theorem coordinatesReduced_kernel_at (x : M.normLattice π s) :
    S.coordinatesReduced s x=0 ↔ x ∈ M.quadraticKernel D s := by
  obtain ⟨w,rfl⟩ := (S.normEquiv s).surjective x
  rw [S.coordinatesReduced_apply,S.kernel_at]
  simp only [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,funext_iff,Pi.zero_apply]

/-- The residual quotient at the plane's scale retains both plane coordinates. -/
def residualEquivAt :
    letI := L.residualModule D s
    letI := M.residualModule D s
    M.Residual D s ≃ₗ[κ] (L.Residual D s × (Fin 2 → κ)) := by
  letI := L.residualModule D s
  letI := M.residualModule D s
  exact targetEquivAt M D s (S.coordinatesReduced s)
    (S.coordinatesReduced_surjective s) (S.coordinatesReduced_kernel_at)

/-- Off the plane's scale the entire scaled plane lies in the quadratic kernel. -/
def residualEquivOff (i : ℕ) (hi : i ≠ s) :
    letI := L.residualModule D i
    letI := M.residualModule D i
    M.Residual D i ≃ₗ[κ] L.Residual D i := by
  letI := L.residualModule D i
  letI := M.residualModule D i
  letI := Module.compHom (L.Residual D i) D.reduction
  letI := Module.compHom (Fin 2 → κ) D.reduction
  let f : M.normLattice π i →ₗ[A] L.Residual D i :=
    (LinearMap.fst A (L.Residual D i) (Fin 2 → κ)).comp (S.coordinatesReduced i)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := S.coordinatesReduced_surjective i (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have hk : ∀ x, f x=0 ↔ x ∈ M.quadraticKernel D i := by
    intro x
    obtain ⟨w,rfl⟩ := (S.normEquiv i).surjective x
    change (S.coordinatesReduced i (S.normEquiv i w)).1=0 ↔ _
    rw [S.coordinatesReduced_apply,S.kernel_off i hi]
    exact Submodule.Quotient.mk_eq_zero _
  exact targetEquivAt M D i f hf hk

/-- The comparison reduces the norm representative in the summand coordinates. -/
theorem residualEquivAt_mk (x : L.normLattice π s × (Fin 2 → A)) :
    S.residualEquivAt (Submodule.Quotient.mk (S.normEquiv s x)) =
      (Submodule.Quotient.mk x.1, fun j => D.reduction (x.2 j)) :=
  S.coordinatesReduced_apply s x

theorem residualEquivOff_mk (i : ℕ) (hi : i ≠ s)
    (x : L.normLattice π i × (Fin 2 → A)) :
    S.residualEquivOff i hi (Submodule.Quotient.mk (S.normEquiv i x)) =
      Submodule.Quotient.mk x.1 :=
  congrArg Prod.fst (S.coordinatesReduced_apply i x)

/-- At the plane's scale the residual form has the added form `ab`. -/
theorem residualEquivAt_quadratic (z : M.Residual D s) :
    M.residualQuadratic D s z =
      L.residualQuadratic D s (S.residualEquivAt z).1 +
        (S.residualEquivAt z).2 0 * (S.residualEquivAt z).2 1 := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (M.quadraticKernel D s) z
  obtain ⟨w,rfl⟩ := (S.normEquiv s).surjective x
  rw [S.residualEquivAt_mk]
  have hq := S.reducedQuadratic s w
  rw [ite_eq_left (rfl : s = s), one_mul] at hq
  simpa only [residualQuadratic_mk, reducedIntegralQuadratic_apply] using hq

/-- Off the plane's scale the comparison preserves the residual form. -/
theorem residualEquivOff_quadratic (i : ℕ) (hi : i ≠ s) (z : M.Residual D i) :
    M.residualQuadratic D i z = L.residualQuadratic D i (S.residualEquivOff i hi z) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (M.quadraticKernel D i) z
  obtain ⟨w,rfl⟩ := (S.normEquiv i).surjective x
  rw [S.residualEquivOff_mk]
  simpa only [residualQuadratic_mk, reducedIntegralQuadratic_apply,
    ite_eq_right hi, zero_mul, add_zero] using S.reducedQuadratic i w

include S in
/-- Every index is covered, including a zero remaining residual space. -/
theorem residualDimension_eq (i : ℕ) :
    M.residualDimension D i = L.residualDimension D i+(if i=s then 2 else 0) := by
  by_cases hi : i=s
  · subst i
    letI := L.residualModule D s
    letI := M.residualModule D s
    letI := L.residual_finiteDimensional D s
    rw [if_pos rfl]
    change Module.finrank κ (M.Residual D s) = Module.finrank κ (L.Residual D s)+2
    simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
      Module.finrank_self,mul_one] using S.residualEquivAt.finrank_eq
  · letI := L.residualModule D i
    letI := M.residualModule D i
    rw [if_neg hi,add_zero]
    exact (S.residualEquivOff i hi).finrank_eq

include S in
/-- Adding two at the unique scale does not create an odd residual index. -/
theorem oddResidualIndices_eq : M.oddResidualIndices D = L.oddResidualIndices D := by
  ext i
  rw [M.mem_oddResidualIndices,L.mem_oddResidualIndices,S.residualDimension_eq]
  by_cases hi : i=s
  · rw [if_pos hi]
    have ho : Odd (L.residualDimension D i+2) ↔ Odd (L.residualDimension D i) := by
      rw [Nat.odd_add]
      simp
    constructor
    · rintro ⟨_,h⟩
      have hd := ho.mp h
      refine ⟨?_,hd⟩
      obtain ⟨k,hk⟩ := hd
      omega
    · rintro ⟨h,hodd⟩
      exact ⟨by omega,ho.mpr hodd⟩
  · simp only [if_neg hi,add_zero]

end ScaledHyperbolicSplitting
end LocalDensityMass.BasedLattice
