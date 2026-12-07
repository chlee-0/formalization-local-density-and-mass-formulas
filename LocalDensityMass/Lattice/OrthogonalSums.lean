import LocalDensityMass.Invariants.DefectApproximation
import Mathlib.Data.ENat.Lattice

/-! Orthogonal submodule sums and scalar images. These do not construct
an integral modular Jordan splitting. All invariants use the h/Q. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n)

/-- Orthogonality of the embedded submodules, allowing zero blocks. -/
def OrthogonalFamily {ι : Type*} (S : ι → Submodule A (Fin n → A)) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, L.h x y = 0

/-- The scale ideal of an orthogonal sum is the sum of block scales. -/
theorem scaleIdeal_iSup {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) :
    L.scaleIdeal (⨆ j, S j) = ⨆ j, L.scaleIdeal (S j) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change L.h (x : Fin n → A) (y : Fin n → A) ∈ ⨆ j, L.scaleIdeal (S j)
    refine Submodule.iSup_induction S (motive := fun x => L.h x (y : Fin n → A) ∈ ⨆ j, L.scaleIdeal (S j)) x.property (fun i x hx => ?_) (by simp)
      (fun x z hx hz => by simpa using (⨆ j, L.scaleIdeal (S j)).add_mem hx hz)
    refine Submodule.iSup_induction S (motive := fun y => L.h x y ∈ ⨆ j, L.scaleIdeal (S j)) y.property (fun j y hy => ?_) (by simp)
      (fun y z hy hz => by simpa using (⨆ j, L.scaleIdeal (S j)).add_mem hy hz)
    by_cases hij : i = j
    · subst j
      exact (le_iSup (fun j => L.scaleIdeal (S j)) i)
        (L.pairing_mem_scaleIdeal (S i) ⟨x,hx⟩ ⟨y,hy⟩)
    · simp [hS i j hij x hx y hy]
  · exact iSup_le (fun j => L.scaleIdeal_mono (le_iSup S j))

/-- Additive norm groups retain all component contributions, including 2 scale. -/
theorem normGroup_iSup {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) :
    L.normGroup (⨆ j, S j) = ⨆ j, L.normGroup (S j) := by
  let G := ⨆ j, L.normGroup (S j)
  have htwo : ∀ c ∈ (⨆ j, L.scaleIdeal (S j)), 2*c ∈ G := by
    intro c hc
    refine Submodule.iSup_induction (fun j => L.scaleIdeal (S j)) (motive := fun c => 2*c ∈ G) hc
      (fun j c hc => ?_) (by simp [G]) (fun x y hx hy => ?_)
    · apply (le_iSup (fun j => L.normGroup (S j)) j)
      exact ⟨0,c,hc,by simp⟩
    · simpa [mul_add] using G.add_mem hx hy
  have hnorm : ∀ x ∈ (⨆ j, S j), L.Q x ∈ G := by
    intro x hx
    refine Submodule.iSup_induction' S (motive := fun x _ => L.Q x ∈ G)
      (fun j x hx => ?_) (by simp [G]) (fun x y hx hy ix iy => ?_) hx
    · exact (le_iSup (fun j => L.normGroup (S j)) j) ⟨⟨x,hx⟩,0,by simp,by simp⟩
    · have hp := L.Q_polar x y
      dsimp [QuadraticMap.polar] at hp
      have hc : 2*L.h x y ∈ G := htwo _ (by
        rw [← L.scaleIdeal_iSup S hS]
        exact L.pairing_mem_scaleIdeal _ ⟨x,hx⟩ ⟨y,hy⟩)
      have heq : L.Q (x+y) = L.Q x+L.Q y+2*L.h x y := by linear_combination hp
      change L.Q (x+y) ∈ G
      rw [heq]
      exact G.add_mem (G.add_mem ix iy) hc
  apply le_antisymm
  · rintro z ⟨x,c,hc,rfl⟩
    exact G.add_mem (hnorm x x.property) (htwo c (by rwa [L.scaleIdeal_iSup S hS] at hc))
  · exact iSup_le (fun j => L.normGroup_mono (le_iSup S j))

/-- The norm ideal of an orthogonal sum is the sum of block norms. -/
theorem normIdeal_iSup {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) :
    L.normIdeal (⨆ j, S j) = ⨆ j, L.normIdeal (S j) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hg : L.Q x ∈ L.normGroup (⨆ j, S j) := ⟨x,0,by simp,by simp⟩
    rw [L.normGroup_iSup S hS] at hg
    exact (iSup_le (fun j => (L.normGroup_le_normIdeal (S j)).trans
      (show (L.normIdeal (S j)).toAddSubgroup ≤ (⨆ j, L.normIdeal (S j)).toAddSubgroup from le_iSup (fun j => L.normIdeal (S j)) j))) hg
  · exact iSup_le (fun j => L.normIdeal_mono (le_iSup S j))

/-- The submodule rS, without changing the bilinear form. -/
def scalarLattice (_L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A)) (r : A) : Submodule A (Fin n → A) :=
  S.map (r • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A)))

theorem mem_scalarLattice (S : Submodule A (Fin n → A)) (r : A) (x : Fin n → A) :
    x ∈ L.scalarLattice S r ↔ ∃ y ∈ S, r • y = x := by
  simp [scalarLattice,Submodule.mem_map]

/-- Scalar images multiply scale by r², even when r or S is zero. -/
theorem scaleIdeal_scalarLattice (S : Submodule A (Fin n → A)) (r : A) :
    L.scaleIdeal (L.scalarLattice S r) = Ideal.span {r^2}*L.scaleIdeal S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    obtain ⟨u,hu,hux⟩ := (L.mem_scalarLattice S r x).mp x.property
    obtain ⟨v,hv,hvy⟩ := (L.mem_scalarLattice S r y).mp y.property
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨L.h u v,L.pairing_mem_scaleIdeal S ⟨u,hu⟩ ⟨v,hv⟩,?_⟩
    change r^2*L.h u v = L.h (x : Fin n → A) (y : Fin n → A)
    rw [← hux,← hvy]
    simp [pow_two,mul_assoc]
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hc
      have hx : r • (x : Fin n → A) ∈ L.scalarLattice S r :=
        (L.mem_scalarLattice S r _).mpr ⟨x,x.property,rfl⟩
      have hy : r • (y : Fin n → A) ∈ L.scalarLattice S r :=
        (L.mem_scalarLattice S r _).mpr ⟨y,y.property,rfl⟩
      simpa [pow_two,mul_assoc,mul_left_comm] using
        L.pairing_mem_scaleIdeal _ ⟨_,hx⟩ ⟨_,hy⟩
    | zero => simp
    | add x y hx hy ix iy => simpa [mul_add] using (L.scaleIdeal _).add_mem ix iy
    | smul t x hx ix => simpa [smul_eq_mul,mul_left_comm] using (L.scaleIdeal _).mul_mem_left t ix

/-- Scalar images multiply norm by r², without positivity or primitive blocks. -/
theorem normIdeal_scalarLattice (S : Submodule A (Fin n → A)) (r : A) :
    L.normIdeal (L.scalarLattice S r) = Ideal.span {r^2}*L.normIdeal S := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hyx⟩ := (L.mem_scalarLattice S r x).mp x.property
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨L.Q y,L.norm_mem_normIdeal S ⟨y,hy⟩,?_⟩
    change r^2*L.Q y = L.Q (x : Fin n → A)
    rw [← hyx,QuadraticMap.map_smul]
    simp [pow_two]
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x,rfl⟩ := hc
      have hx : r • (x : Fin n → A) ∈ L.scalarLattice S r :=
        (L.mem_scalarLattice S r _).mpr ⟨x,x.property,rfl⟩
      simpa only [QuadraticMap.map_smul,smul_eq_mul,pow_two] using L.norm_mem_normIdeal _ ⟨_,hx⟩
    | zero => simp
    | add x y hx hy ix iy => simpa [mul_add] using (L.normIdeal _).add_mem ix iy
    | smul t x hx ix => simpa [smul_eq_mul,mul_left_comm] using (L.normIdeal _).mul_mem_left t ix

/-- Exact additive-group scalar transport; the square coefficient stays in A. -/
theorem mem_normGroup_scalarLattice (S : Submodule A (Fin n → A)) (r z : A) :
    z ∈ L.normGroup (L.scalarLattice S r) ↔ ∃ w ∈ L.normGroup S, r^2*w = z := by
  constructor
  · rintro ⟨x,c,hc,rfl⟩
    obtain ⟨y,hy,hyx⟩ := (L.mem_scalarLattice S r x).mp x.property
    rw [L.scaleIdeal_scalarLattice S r] at hc
    obtain ⟨d,hd,hcd⟩ := Ideal.mem_span_singleton_mul.mp hc
    refine ⟨L.Q y+2*d,⟨⟨y,hy⟩,d,hd,rfl⟩,?_⟩
    rw [← hyx,← hcd,QuadraticMap.map_smul]
    simp only [smul_eq_mul]
    ring
  · rintro ⟨w,⟨y,d,hd,rfl⟩,rfl⟩
    refine ⟨⟨r • (y : Fin n → A),(L.mem_scalarLattice S r _).mpr ⟨y,y.property,rfl⟩⟩,
      r^2*d,?_,?_⟩
    · rw [L.scaleIdeal_scalarLattice S r]
      exact Ideal.mem_span_singleton_mul.mpr ⟨d,hd,rfl⟩
    · simp only [QuadraticMap.map_smul,smul_eq_mul]
      ring

/-- Maximal contained ideals commute with the square scalar transport. -/
theorem normGroupCore_scalarLattice (S : Submodule A (Fin n → A)) (r : A) :
    L.normGroupCore (L.scalarLattice S r) = Ideal.span {r^2}*L.normGroupCore S := by
  apply le_antisymm
  · intro c hc
    obtain ⟨z,hz,hzc⟩ := (L.mem_normGroup_scalarLattice S r c).mp
      (L.normGroupCore_le_normGroup _ hc)
    by_cases hr : r = 0
    · subst r
      have hc0 : c = 0 := by simpa using hzc.symm
      simp [hc0]
    · apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨z,?_,hzc⟩
      intro t
      obtain ⟨w,hw,heq⟩ := (L.mem_normGroup_scalarLattice S r (t*c)).mp (hc t)
      have hwz : w = t*z := mul_left_cancel₀ (pow_ne_zero 2 hr) (by rw [heq,← hzc]; ring)
      simpa [hwz] using hw
  · intro c hc t
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hc
    apply (L.mem_normGroup_scalarLattice S r _).mpr
    exact ⟨t*z,hz t,by ring⟩

/-- The source weight scaling, with the restricted form and all zero controls. -/
theorem weightIdeal_scalarLattice (S : Submodule A (Fin n → A)) (r π : A) :
    L.weightIdeal (L.scalarLattice S r) π = Ideal.span {r^2}*L.weightIdeal S π := by
  simp only [weightIdeal,L.scaleIdeal_scalarLattice,L.normGroupCore_scalarLattice,Ideal.mul_sup]
  congr 1 <;> ac_rfl

/-- Orthogonality is preserved by independent integral scalars. -/
theorem OrthogonalFamily.scalarLattice {ι : Type*} {S : ι → Submodule A (Fin n → A)}
    (hS : L.OrthogonalFamily S) (r : ι → A) :
    L.OrthogonalFamily (fun j => L.scalarLattice (S j) (r j)) := by
  intro i j hij x hx y hy
  obtain ⟨u,hu,rfl⟩ := (L.mem_scalarLattice (S i) (r i) x).mp hx
  obtain ⟨v,hv,rfl⟩ := (L.mem_scalarLattice (S j) (r j) y).mp hy
  simp [hS i j hij u hu v hv]

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.DVR
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (π : A) (hπ : Irreducible π)

/-- Ideal sums take the infimum of extended exponents; empty sums give ∞. -/
theorem idealExponent_iSup {ι : Type*} (I : ι → Ideal A) :
    idealExponent π hπ (⨆ j, I j) = ⨅ j, idealExponent π hπ (I j) := by
  apply le_antisymm
  · exact le_iInf (fun j => idealExponent_antitone π hπ (le_iSup I j))
  · by_cases hI : (⨆ j, I j) = ⊥
    · simp [hI]
    obtain ⟨k,hk,hIk⟩ := idealExponent_spec π hπ hI
    by_contra hn
    have hlt : (k : ℕ∞) < ⨅ j, idealExponent π hπ (I j) := by
      rw [hk] at hn
      exact lt_of_not_ge hn
    have hle : (⨆ j, I j) ≤ Ideal.span {π^(k+1)} := by
      apply iSup_le
      intro j
      apply (idealExponent_le_iff π hπ _ _).mp
      rw [idealExponent_span_pow]
      have := (ENat.add_one_le_iff (ENat.coe_ne_top k)).mpr
        (hlt.trans_le (iInf_le (fun j => idealExponent π hπ (I j)) j))
      simpa using this
    rw [hIk,span_pow_le_span_pow_iff π hπ] at hle
    omega

end LocalDensityMass.DVR


namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (D : LocalDensityMass.DyadicBase A κ)

/-- Orthogonal sums take the minimum of norm exponents, including zero blocks. -/
theorem normExponent_iSup {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) :
    L.normExponent (⨆ j, S j) D.uniformizer D.uniformizer_irreducible =
      ⨅ j, L.normExponent (S j) D.uniformizer D.uniformizer_irreducible := by
  simp only [normExponent,L.normIdeal_iSup S hS,DVR.idealExponent_iSup]

/-- The scalar-image norm exponent, with zero norm at infinity. -/
theorem normExponent_scalarLattice (S : Submodule A (Fin n → A)) (k : ℕ) :
    L.normExponent (L.scalarLattice S (D.uniformizer^k)) D.uniformizer D.uniformizer_irreducible =
      (2*k : ℕ)+L.normExponent S D.uniformizer D.uniformizer_irreducible := by
  simp only [normExponent,L.normIdeal_scalarLattice,DVR.idealExponent_mul]
  rw [← pow_mul,DVR.idealExponent_span_pow]
  simp [Nat.mul_comm]

/-- First equality of eq:beta-scalar-norm-weight for orthogonal scalar images. -/
theorem scalarSum_normExponent {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) (k : ι → ℕ) :
    L.normExponent (⨆ j, L.scalarLattice (S j) (D.uniformizer^(k j)))
      D.uniformizer D.uniformizer_irreducible =
      ⨅ j, ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible) := by
  rw [L.normExponent_iSup D _ (hS.scalarLattice L _)]
  simp only [L.normExponent_scalarLattice]

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- A component generator whose norm ideal contains every block norm generates the sum. -/
theorem normGenerator_iSup {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) (p : ι) {a : A} (ha : L.IsNormGenerator (S p) a)
    (hmin : ∀ j, L.normIdeal (S j) ≤ L.normIdeal (S p)) :
    L.IsNormGenerator (⨆ j, S j) a := by
  refine ⟨L.normGroup_mono (le_iSup S p) ha.1,?_⟩
  rw [L.normIdeal_iSup S hS,ha.2]
  exact le_antisymm (le_iSup (fun j => L.normIdeal (S j)) p) (iSup_le hmin)

/-- Source weight candidate for orthogonal blocks and their norm generators. -/
def orthogonalWeightCandidate {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (b : ι → A) (a : A) : FractionalIdeal A⁰ F :=
  (∑ j, L.fractionalWeight (S j) D.uniformizer) +
    ∑ j, QuadraticDefect.scaled (algebraMap A F a) (algebraMap A F (b j))

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem weightIdeal_mono {S T : Submodule A (Fin n → A)} (hST : S ≤ T) (π : A) :
    L.weightIdeal S π ≤ L.weightIdeal T π := by
  apply sup_le_sup (mul_le_mul_right (L.scaleIdeal_mono hST) _)
  apply mul_le_mul_right
  intro c hc r
  exact L.normGroup_mono hST (hc r)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- Ideal-level weight equality on orthogonal sums. No best-error attainment is assumed. -/
theorem orthogonalSum_weight {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j))
    {a : A} (ha : L.IsNormGenerator (⨆ j, S j) a) :
    L.fractionalWeight (⨆ j, S j) D.uniformizer = L.orthogonalWeightCandidate D S b a := by
  classical
  let C := L.orthogonalWeightCandidate D S b a
  have hWj : ∀ j, L.fractionalWeight (S j) D.uniformizer ≤ C := by
    intro j
    unfold C orthogonalWeightCandidate
    apply le_trans ?_ le_sup_left
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact le_sup_right
  have hDj : ∀ j, QuadraticDefect.scaled (algebraMap A F a) (algebraMap A F (b j)) ≤ C := by
    intro j
    unfold C orthogonalWeightCandidate
    apply le_trans ?_ le_sup_right
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact le_sup_right
  have hCW : C ≤ L.fractionalWeight (⨆ j, S j) D.uniformizer := by
    apply sup_le
    · apply Finset.sum_induction _ (fun I : FractionalIdeal A⁰ F =>
        I ≤ L.fractionalWeight (⨆ j, S j) D.uniformizer)
      · exact fun _ _ hx hy => sup_le hx hy
      · exact bot_le
      · intro j hj
        exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (L.weightIdeal_mono (le_iSup S j) _)
    · apply Finset.sum_induction _ (fun I : FractionalIdeal A⁰ F =>
        I ≤ L.fractionalWeight (⨆ j, S j) D.uniformizer)
      · exact fun _ _ hx hy => sup_le hx hy
      · exact bot_le
      · intro j hj
        exact L.scaledDefect_le_weight _ D ha (L.normGroup_mono (le_iSup S j) (hb j).1)
  by_cases ha0 : a = 0
  · have hz : Ideal.span ({a} : Set A) = (⊥ : Ideal A) := Ideal.span_singleton_eq_bot.mpr ha0
    have hN : L.normIdeal (⨆ j, S j) = (⊥ : Ideal A) := ha.2.symm.trans hz
    have hW0 : L.weightIdeal (⨆ j, S j) D.uniformizer = ⊥ := by
      apply le_antisymm _ bot_le
      exact (L.weightIdeal_le_normIdeal (⨆ j, S j) D.uniformizer).trans hN.le
    have hW : L.fractionalWeight (⨆ j, S j) D.uniformizer = 0 := by
      unfold fractionalWeight
      rw [hW0]
      rfl
    exact le_antisymm (by rw [hW]; exact bot_le) hCW
  obtain ⟨J,hJ⟩ := (FractionalIdeal.le_one_iff_exists_coeIdeal (J := C)).mp (hCW.trans (by
    exact FractionalIdeal.coeIdeal_le_one))
  have htwo : Ideal.span {(2 : A)}*L.scaleIdeal (⨆ j, S j) ≤ J := by
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro c hc
    rw [L.scaleIdeal_iSup S hS] at hc
    refine Submodule.iSup_induction (fun j => L.scaleIdeal (S j))
      (motive := fun c => 2*c ∈ J) hc (fun j c hc => ?_) (by simp)
      (fun x y hx hy => by simpa [mul_add] using J.add_mem hx hy)
    have hw : 2*c ∈ L.weightIdeal (S j) D.uniformizer := L.two_mul_mem_weightIdeal (S j) D.uniformizer hc
    have hm := hWj j ((FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨2*c,hw,rfl⟩)
    rw [← hJ,FractionalIdeal.mem_coeIdeal] at hm
    obtain ⟨d,hd,heq⟩ := hm
    change 2*c ∈ J
    exact (IsFractionRing.injective A F heq) ▸ hd
  have hJ0 : J ≠ ⊥ := by
    intro hz
    have hm' : 2*a ∈ J := htwo (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (2 : A))
      (L.normIdeal_le_scaleIdeal _ (L.normGroup_le_normIdeal _ ha.1)))
    rw [hz] at hm'
    exact mul_ne_zero two_ne_zero ha0 hm'
  have hJa : J ≤ Ideal.span {a} := by
    apply (FractionalIdeal.coeIdeal_le_coeIdeal F).mp
    rw [hJ,ha.2]
    exact hCW.trans (L.fractionalWeight_le_norm _ _)
  have hroots : ∀ j, ∃ t : A, b j-a*t^2 ∈ J := by
    intro j
    apply QuadraticDefect.exists_integral_error (F := F) D.uniformizer D.uniformizer_irreducible a (b j) ha0 J hJ0
    · rw [ha.2]
      exact L.normGroup_le_normIdeal _ (L.normGroup_mono (le_iSup S j) (hb j).1)
    · exact hJa
    · rw [hJ]
      exact hDj j
  have happrox : ∀ z ∈ L.normGroup (⨆ j, S j), ∃ t : A, z-a*t^2 ∈ J := by
    let T := L.squareIdealGroup (⨆ j, S j) J a
      (L.normIdeal_le_scaleIdeal _ (L.normGroup_le_normIdeal _ ha.1)) htwo
    have hGT : (⨆ j, L.normGroup (S j)) ≤ T := by
      apply iSup_le
      intro j z hz
      obtain ⟨u,w,hw,rfl⟩ := (L.normGroupDecomposition_of_generator (S j) D (hb j) z).mp hz
      obtain ⟨t,ht⟩ := hroots j
      have hwJ : w ∈ J := by
        have hm := hWj j ((FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w,hw,rfl⟩)
        rw [← hJ,FractionalIdeal.mem_coeIdeal] at hm
        obtain ⟨d,hd,heq⟩ := hm
        exact (IsFractionRing.injective A F heq) ▸ hd
      refine ⟨t*u,?_⟩
      convert J.add_mem (J.mul_mem_left (u^2) ht) hwJ using 1; ring
    intro z hz
    rw [L.normGroup_iSup S hS] at hz
    exact hGT hz
  apply le_antisymm ?_ hCW
  rw [← hJ]
  exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (L.weightIdeal_minimal _ D ha J htwo happrox)

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (D : LocalDensityMass.DyadicBase A κ)

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Norm generators scale with r², including zero blocks and scalars. -/
theorem IsNormGenerator.scalarLattice (S : Submodule A (Fin n → A)) {a : A}
    (ha : L.IsNormGenerator S a) (r : A) :
    L.IsNormGenerator (L.scalarLattice S r) (r^2*a) := by
  refine ⟨(L.mem_normGroup_scalarLattice S r _).mpr ⟨a,ha.1,rfl⟩,?_⟩
  rw [L.normIdeal_scalarLattice,← ha.2,Ideal.span_singleton_mul_span_singleton]

/-- Weight exponents scale with 2k, retaining infinity for zero weight. -/
theorem weightExponent_scalarLattice (S : Submodule A (Fin n → A)) (k : ℕ) :
    L.weightExponent (L.scalarLattice S (D.uniformizer^k)) D.uniformizer D.uniformizer_irreducible =
      (2*k : ℕ)+L.weightExponent S D.uniformizer D.uniformizer_irreducible := by
  simp only [weightExponent,L.weightIdeal_scalarLattice,DVR.idealExponent_mul]
  rw [← pow_mul,DVR.idealExponent_span_pow]
  simp [Nat.mul_comm]

/-- Finite nonempty block families have a minimizing norm exponent. -/
theorem scalarSum_exists_minimizer {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : ι → Submodule A (Fin n → A)) (k : ι → ℕ) :
    ∃ p, ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible) := by
  classical
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j => (2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)
    Finset.univ_nonempty
  exact ⟨p,fun j => hmin j (Finset.mem_univ j)⟩

/-- A source minimizing block supplies the norm generator of the scalar sum. -/
theorem scalarSum_normGenerator {ι : Type*} (S : ι → Submodule A (Fin n → A))
    (hS : L.OrthogonalFamily S) (k : ι → ℕ) (b : ι → A)
    (hb : ∀ j, L.IsNormGenerator (S j) (b j)) (p : ι)
    (hmin : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.IsNormGenerator (⨆ j, L.scalarLattice (S j) (D.uniformizer^(k j)))
      ((D.uniformizer^(k p))^2*b p) := by
  apply L.normGenerator_iSup _ (hS.scalarLattice L _) p ((hb p).scalarLattice L _ _)
  intro j
  apply (DVR.idealExponent_le_iff D.uniformizer D.uniformizer_irreducible _ _).mp
  change L.normExponent _ D.uniformizer D.uniformizer_irreducible ≤
    L.normExponent _ D.uniformizer D.uniformizer_irreducible
  simpa only [L.normExponent_scalarLattice] using hmin j

/-- The orthogonal scalar-sum weight identity at the ideal level. -/
theorem scalarSum_weight {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (k : ι → ℕ) (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j)) (p : ι)
    (hmin : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.fractionalWeight (⨆ j, L.scalarLattice (S j) (D.uniformizer^(k j))) D.uniformizer =
      L.orthogonalWeightCandidate D (fun j => L.scalarLattice (S j) (D.uniformizer^(k j)))
        (fun j => (D.uniformizer^(k j))^2*b j) ((D.uniformizer^(k p))^2*b p) := by
  exact L.orthogonalSum_weight D _ (hS.scalarLattice L _) _
    (fun j => (hb j).scalarLattice L _ _) (L.scalarSum_normGenerator D S hS k b hb p hmin)

end LocalDensityMass.BasedLattice
