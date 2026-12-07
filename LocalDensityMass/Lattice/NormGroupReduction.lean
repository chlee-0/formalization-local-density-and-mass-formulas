import LocalDensityMass.Foundations.LatticeTheory.FractionalInvariants
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

/-! Algebraic reduction of O'Meara's norm-group decomposition to basis norms.
No square approximation, defect formula, or completeness theorem is assumed.
The finite basis criterion exposes the arithmetic step, proved separately
in SquareApproximation.lean. -/

noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))

theorem weightIdeal_le_normGroupCore (π : A) :
    L.weightIdeal S π ≤ L.normGroupCore S :=
  sup_le (L.normGroupCore_contains_two_scale S) Ideal.mul_le_right

theorem weightIdeal_le_normGroup (π : A) :
    (L.weightIdeal S π).toAddSubgroup ≤ L.normGroup S :=
  le_trans (L.weightIdeal_le_normGroupCore S π) (L.normGroupCore_le_normGroup S)

theorem two_mul_mem_weightIdeal (π : A) {b : A} (hb : b ∈ L.scaleIdeal S) :
    2*b ∈ L.weightIdeal S π :=
  L.two_scaleIdeal_le_weightIdeal S π
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) hb)

/-- The set a A² + weight is additive: its cross terms lie in 2 scale.
The coefficient need only belong to the scale ideal. -/
def squareWeightGroup (π a : A) (ha : a ∈ L.scaleIdeal S) : AddSubgroup A where
  carrier := {z | ∃ t : A, ∃ w ∈ L.weightIdeal S π, z = a*t^2+w}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨t,w,hw,rfl⟩ ⟨u,v,hv,rfl⟩
    refine ⟨t+u, w+v-2*(a*t*u), (L.weightIdeal S π).sub_mem
      ((L.weightIdeal S π).add_mem hw hv) (L.two_mul_mem_weightIdeal S π ?_), ?_⟩
    · simpa [mul_comm, mul_left_comm, mul_assoc] using
        (L.scaleIdeal S).mul_mem_left (t*u) ha
    · ring
  neg_mem' := by
    rintro z ⟨t,w,hw,rfl⟩
    refine ⟨t, -(2*(a*t^2))-w, (L.weightIdeal S π).sub_mem
      ((L.weightIdeal S π).neg_mem (L.two_mul_mem_weightIdeal S π ?_)) hw, ?_⟩
    · simpa [mul_comm] using (L.scaleIdeal S).mul_mem_left (t^2) ha
    · ring

theorem mem_squareWeightGroup_iff (π a : A) (ha : a ∈ L.scaleIdeal S) (z : A) :
    z ∈ L.squareWeightGroup S π a ha ↔
      ∃ t : A, ∃ w ∈ L.weightIdeal S π, z = a*t^2+w := Iff.rfl

theorem weightIdeal_le_squareWeightGroup (π a : A) (ha : a ∈ L.scaleIdeal S) :
    (L.weightIdeal S π).toAddSubgroup ≤ L.squareWeightGroup S π a ha := by
  intro w hw
  exact ⟨0,w,hw,by simp⟩

theorem squareWeightGroup_square_smul (π a : A) (ha : a ∈ L.scaleIdeal S)
    (r : A) {z : A} (hz : z ∈ L.squareWeightGroup S π a ha) :
    r^2*z ∈ L.squareWeightGroup S π a ha := by
  obtain ⟨t,w,hw,rfl⟩ := hz
  exact ⟨r*t, r^2*w, (L.weightIdeal S π).mul_mem_left _ hw, by ring⟩

theorem squareWeightGroup_le_normGroup (π a : A) (ha : a ∈ L.normGroup S) :
    L.squareWeightGroup S π a
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha)) ≤ L.normGroup S := by
  rintro z ⟨t,w,hw,rfl⟩
  exact (L.normGroup S).add_mem
    (by simpa [mul_comm] using L.normGroup_square_smul S t ha)
    (L.weightIdeal_le_normGroup S π hw)

/-- This is a proposition to prove, not a new definition of the norm group. -/
def HasNormGroupDecomposition (π a : A) : Prop :=
  ∀ z : A, z ∈ L.normGroup S ↔
    ∃ t : A, ∃ w ∈ L.weightIdeal S π, z = a*t^2+w

/-- With a in the norm group, the only missing direction is Q(S). -/
theorem normGroupDecomposition_iff_norms (π a : A) (ha : a ∈ L.normGroup S) :
    L.HasNormGroupDecomposition S π a ↔
      ∀ x : S, ∃ t : A, ∃ w ∈ L.weightIdeal S π, L.Q x = a*t^2+w := by
  constructor
  · intro h x
    exact (h (L.Q x)).mp ⟨x,0,by simp,by simp⟩
  · intro h z
    constructor
    · rintro ⟨x,c,hc,rfl⟩
      let ha' := L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha)
      have hx : L.Q x ∈ L.squareWeightGroup S π a ha' := h x
      have hc' : 2*c ∈ L.squareWeightGroup S π a ha' :=
        L.weightIdeal_le_squareWeightGroup S π a ha'
          (L.two_mul_mem_weightIdeal S π hc)
      exact (L.squareWeightGroup S π a ha').add_mem hx hc'
    · intro hz
      exact L.squareWeightGroup_le_normGroup S π a ha hz

/-- Membership for a spanning family suffices; cross terms are already in weight. -/
theorem norms_mem_squareWeightGroup_of_span {ι : Type*} (v : ι → S)
    (hspan : Submodule.span A (Set.range v) = ⊤) (π a : A)
    (ha : a ∈ L.scaleIdeal S)
    (hv : ∀ j, L.Q (v j) ∈ L.squareWeightGroup S π a ha) (x : S) :
    L.Q x ∈ L.squareWeightGroup S π a ha := by
  have hx : x ∈ Submodule.span A (Set.range v) := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hv j
  | zero => simp
  | add x y hx hy ix iy =>
      have hp := L.Q_polar x y
      dsimp [QuadraticMap.polar] at hp
      have heq : L.Q ((x+y : S) : Fin n → A) = L.Q x + L.Q y + 2*L.h x y := by
        change L.Q ((x : Fin n → A)+y) = _
        linear_combination hp
      rw [heq]
      exact (L.squareWeightGroup S π a ha).add_mem
        ((L.squareWeightGroup S π a ha).add_mem ix iy)
        (L.weightIdeal_le_squareWeightGroup S π a ha
          (L.two_mul_mem_weightIdeal S π (L.pairing_mem_scaleIdeal S x y)))
  | smul r x hx ix =>
      change L.Q (r • (x : Fin n → A)) ∈ _
      simpa only [QuadraticMap.map_smul, smul_eq_mul, pow_two] using
        L.squareWeightGroup_square_smul S π a ha r ix

/-- Exact finite-basis reduction of the decomposition, including rank zero. -/
theorem normGroupDecomposition_iff_basis {ι : Type*} (b : Module.Basis ι A S)
    (π a : A) (ha : a ∈ L.normGroup S) :
    L.HasNormGroupDecomposition S π a ↔
      ∀ j, ∃ t : A, ∃ w ∈ L.weightIdeal S π, L.Q (b j) = a*t^2+w := by
  rw [L.normGroupDecomposition_iff_norms S π a ha]
  constructor
  · intro h j; exact h (b j)
  · intro h x
    exact L.norms_mem_squareWeightGroup_of_span S b b.span_eq π a
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha)) h x

/-- The decomposition is unconditional for a one-element basis and its represented norm. -/
theorem normGroupDecomposition_rank_one (b : Module.Basis (Fin 1) A S) (π : A) :
    L.HasNormGroupDecomposition S π (L.Q (b 0)) := by
  apply (L.normGroupDecomposition_iff_basis S b π (L.Q (b 0))
    ⟨b 0,0,by simp,by simp⟩).mpr
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact ⟨1,0,by simp,by simp⟩

/-- The field statement retains integral square coefficients. -/
def HasFractionalNormGroupDecomposition (π : A) (a : F) : Prop :=
  ∀ z : F, z ∈ L.fractionalNormGroup S ↔
    ∃ t : A, ∃ w ∈ L.fractionalWeight S π, z = a*(algebraMap A F t)^2+w

/-- Transport is an equivalence, so it cannot hide the missing arithmetic proof. -/
theorem fractionalNormGroupDecomposition_algebraMap_iff (π a : A) :
    L.HasFractionalNormGroupDecomposition S π (algebraMap A F a) ↔
      L.HasNormGroupDecomposition S π a := by
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨t,w,hw,heq⟩ := (h (algebraMap A F z)).mp
        ((L.mem_fractionalNormGroup_algebraMap_iff S z).mpr hz)
      obtain ⟨v,hv,rfl⟩ := (FractionalIdeal.mem_coeIdeal A⁰).mp hw
      refine ⟨t,v,hv,IsFractionRing.injective A F ?_⟩
      simpa only [map_add, map_mul, map_pow] using heq
    · rintro ⟨t,w,hw,rfl⟩
      apply (L.mem_fractionalNormGroup_algebraMap_iff S _).mp
      apply (h _).mpr
      exact ⟨t,algebraMap A F w,
        (FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w,hw,rfl⟩,
        by simp only [map_add, map_mul, map_pow]⟩
  · intro h z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := (L.mem_fractionalNormGroup_iff S z).mp hz
      obtain ⟨t,w,hw,rfl⟩ := (h v).mp hv
      exact ⟨t,algebraMap A F w,
        (FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w,hw,rfl⟩,
        by simp only [map_add, map_mul, map_pow]⟩
    · rintro ⟨t,w,hw,rfl⟩
      obtain ⟨v,hv,rfl⟩ := (FractionalIdeal.mem_coeIdeal A⁰).mp hw
      apply (L.mem_fractionalNormGroup_iff S _).mpr
      refine ⟨a*t^2+v,(h _).mpr ⟨t,v,hv,rfl⟩,?_⟩
      simp only [map_add, map_mul, map_pow]


omit [IsDomain A] in
/-- Square approximation modulo an ideal is an exact quotient equation. -/
theorem squareApproximation_iff_quotient (I : Ideal A) (q a : A) :
    (∃ t : A, q-a*t^2 ∈ I) ↔
      ∃ t : A ⧸ I, Ideal.Quotient.mk I q = Ideal.Quotient.mk I a * t^2 := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨Ideal.Quotient.mk I t,?_⟩
    have h := (Ideal.Quotient.mk_eq_mk_iff_sub_mem q (a*t^2)).mpr ht
    simpa only [map_mul,map_pow] using h
  · rintro ⟨t,ht⟩
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨u,(Ideal.Quotient.mk_eq_mk_iff_sub_mem q (a*u^2)).mp ?_⟩
    simpa only [map_mul,map_pow] using ht


variable [IsDiscreteValuationRing A]

/-- All integral submodules have a finite basis; this does not give a Jordan splitting. -/
def invariantBasis : Module.Basis (Fin (Module.finrank A S)) A S := Module.finBasis A S

theorem normGroupDecomposition_iff_invariantBasis (π a : A) (ha : a ∈ L.normGroup S) :
    L.HasNormGroupDecomposition S π a ↔
      ∀ j : Fin (Module.finrank A S), ∃ t : A, ∃ w ∈ L.weightIdeal S π,
        L.Q (invariantBasis S j) = a*t^2+w :=
  L.normGroupDecomposition_iff_basis S (invariantBasis S) π a ha

variable [CharZero A]

/-- For the A_i and chosen a_i, the statement is exactly finitely
many square approximations, with the proved canonical modulus π^ω_i. -/
theorem canonicalNormGroupDecomposition_iff_basis (π : A) (hπ : Irreducible π) (i : ℕ) :
    L.HasNormGroupDecomposition (L.pairingLattice π i) π
      (L.canonicalNormGenerator π hπ i) ↔
    ∀ j : Fin (Module.finrank A (L.pairingLattice π i)), ∃ t : A,
      L.Q (invariantBasis (L.pairingLattice π i) j) -
        L.canonicalNormGenerator π hπ i * t^2 ∈
          Ideal.span {π^(L.canonicalWeightExponent π hπ i)} := by
  rw [L.normGroupDecomposition_iff_invariantBasis (L.pairingLattice π i) π
    (L.canonicalNormGenerator π hπ i) (L.canonicalNormGenerator_spec π hπ i).1]
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨t,w,hw,heq⟩
    refine ⟨t,?_⟩
    rw [heq, add_sub_cancel_left]
    rw [← L.canonicalWeightIdeal_eq π hπ i]
    exact hw
  · rintro ⟨t,ht⟩
    refine ⟨t, L.Q (invariantBasis (L.pairingLattice π i) j) -
      L.canonicalNormGenerator π hπ i * t^2, ?_, ?_⟩
    · rw [L.canonicalWeightIdeal_eq π hπ i]
      exact ht
    · ring


variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
variable (D : LocalDensityMass.DyadicBase A κ)

/-- Finite square-approximation solutions for the j-th basis norm of A_i. -/
def CanonicalSquareSolutions (i : ℕ)
    (j : Fin (Module.finrank A (L.pairingLattice D.uniformizer i))) :=
  {t : CongruenceRing D.uniformizer
      (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i) //
    Ideal.Quotient.mk _ (L.Q (invariantBasis (L.pairingLattice D.uniformizer i) j)) =
      Ideal.Quotient.mk _ (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible i)
        * t^2}

instance canonicalSquareSolutions_finite (i : ℕ)
    (j : Fin (Module.finrank A (L.pairingLattice D.uniformizer i))) :
    Finite (L.CanonicalSquareSolutions D i j) := by
  letI := D.quotient_finite
    (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i)
  unfold CanonicalSquareSolutions
  infer_instance

/-- The decomposition at A_i is equivalent to these finite
solution sets being nonempty. SquareApproximation proves their nonemptiness. -/
theorem canonicalNormGroupDecomposition_iff_finite_solutions (i : ℕ) :
    L.HasNormGroupDecomposition (L.pairingLattice D.uniformizer i) D.uniformizer
      (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible i) ↔
      ∀ j, Nonempty (L.CanonicalSquareSolutions D i j) := by
  rw [L.canonicalNormGroupDecomposition_iff_basis D.uniformizer D.uniformizer_irreducible i]
  apply forall_congr'
  intro j
  rw [squareApproximation_iff_quotient]
  exact ⟨fun ⟨t,ht⟩ => ⟨⟨t,ht⟩⟩, fun ⟨⟨t,ht⟩⟩ => ⟨t,ht⟩⟩


end LocalDensityMass.BasedLattice
