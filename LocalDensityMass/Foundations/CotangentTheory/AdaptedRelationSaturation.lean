import LocalDensityMass.Foundations.CotangentTheory.AdaptedGlobalDifferentialSquare

/-! Finite divided rows and all saturated relations are compared in the same
identity coordinates. No finite ideal or linear span is asserted saturated. -/
noncomputable section
namespace LocalDensityMass.PiRelationModule
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Scalar pi-power saturation of a linear relation module. -/
def saturation (π : A) (H : Submodule A M) : Submodule A M where
  carrier := {x | ∃ n : ℕ, π ^ n • x ∈ H}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add]
    apply H.add_mem
    · rw [pow_add, mul_smul, smul_comm]
      exact H.smul_mem (π ^ m) hn
    · simpa only [pow_add, mul_smul] using H.smul_mem (π ^ n) hm
  smul_mem' := by
    rintro a x ⟨n, hn⟩
    exact ⟨n, by rw [smul_comm]; exact H.smul_mem a hn⟩

/-- Every relation belongs to its power saturation, including pi=0. -/
theorem le_saturation (π : A) (H : Submodule A M) : H ≤ saturation π H := by
  intro x hx
  exact ⟨0, by simpa using hx⟩

/-- Images of a power-saturated set lie in the power saturation of its span. -/
theorem linear_span_sandwich {R : Type*} [AddCommGroup R] [Module A R]
    (π : A) (J : Submodule A R) (δ : R →ₗ[A] M) :
    J.map δ ≤ (saturation π J).map δ ∧
      (saturation π J).map δ ≤ saturation π (J.map δ) := by
  constructor
  · exact Submodule.map_mono (le_saturation π J)
  · rintro _ ⟨z, ⟨n, hn⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [← map_smul]
    exact Submodule.mem_map.mpr ⟨π ^ n • z, hn, rfl⟩

/-- Power-saturation bounds remain valid under every linear coordinate map. -/
theorem map_sandwich {V : Type*} [AddCommGroup V] [Module A V]
    (π : A) (H N : Submodule A M) (f : M →ₗ[A] V)
    (h : H ≤ N ∧ N ≤ saturation π H) :
    H.map f ≤ N.map f ∧ N.map f ≤ saturation π (H.map f) :=
  ⟨Submodule.map_mono h.1,
    (Submodule.map_mono h.2).trans (linear_span_sandwich π H f).2⟩

variable {I J : Type*}

/-- The dual diagonal map has 1 on selected coordinates and pi on old ones. -/
def dualDiagonal (π : A) : ((I ⊕ J) →₀ A) →ₗ[A] ((I ⊕ J) →₀ A) :=
  Finsupp.linearCombination A (fun z => Sum.elim (fun _ => (1 : A)) (fun _ => π) z •
    Finsupp.single z 1)

/-- Literal coordinate formula for the dual diagonal. -/
theorem dualDiagonal_apply (π : A) (x : (I ⊕ J) →₀ A) (z : I ⊕ J) :
    dualDiagonal π x z = Sum.elim (fun _ => (1 : A)) (fun _ => π) z * x z := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [dualDiagonal]
  | add x y hx hy => simpa only [map_add, Finsupp.add_apply, mul_add] using congrArg₂ (· + ·) hx hy
  | single w a =>
    simp only [dualDiagonal, Finsupp.linearCombination_single, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with hw
    · subst w; simp [mul_comm]
    · simp

/-- The dual map is injective when pi is a nonzero domain scalar. -/
theorem dualDiagonal_injective [IsDomain A] (π : A) (hπ : π ≠ 0) :
    Function.Injective (dualDiagonal π (I := I) (J := J)) := by
  intro x y h
  ext z
  have hz := congrArg (fun v : (I ⊕ J) →₀ A => v z) h
  change dualDiagonal π x z = dualDiagonal π y z at hz
  rw [dualDiagonal_apply, dualDiagonal_apply] at hz
  cases z with
  | inl i => simpa using hz
  | inr j => exact mul_left_cancel₀ hπ hz

/-- Pi/pi-squared row laws identify the entire old finite span. -/
theorem old_span_dual (π : A) {K : Type*} (x y : K → (I ⊕ J) →₀ A)
    (h : ∀ i z, x i z = Sum.elim (fun _ => π) (fun _ => π ^ 2) z * y i z) :
    Submodule.span A (Set.range x) =
      (Submodule.span A (Set.range y)).map (π • dualDiagonal π) := by
  have heq : x = fun i => (π • dualDiagonal π) (y i) := by
    funext i
    ext z
    rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, dualDiagonal_apply, h]
    cases z <;> simp [pow_two, mul_assoc]
  rw [heq, Submodule.map_span, ← Set.range_comp]
  rfl

end LocalDensityMass.PiRelationModule

namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]

/-- Differentiation of every saturated ring relation gives exactly a sandwich
between the finite differential span and its scalar-power saturation. -/
theorem saturated_differential_sandwich (π : A) (ε : S →ₐ[A] A)
    (f : R →ₐ[A] S) {K : Type*} (y : K → R)
    (hy : ∀ i, ε (f (y i)) = 0) :
    let H := Submodule.span A (Set.range (fun i => d S ε (f (y i))))
    let N := Submodule.span A ((fun z => d S ε (f z)) ''
      {z | ∃ n : ℕ, π ^ n • z ∈ Ideal.span (Set.range y)})
    H ≤ N ∧ N ≤ PiRelationModule.saturation π H := by
  let J := Ideal.span (Set.range y)
  let δ := (dLinear S ε).comp f.toLinearMap
  have heq : (J.restrictScalars A).map δ =
      Submodule.span A (Set.range (fun i => d S ε (f (y i)))) := by
    rw [← Submodule.span_eq (J.restrictScalars A), Submodule.map_span]
    have h := ideal_differential_span (ε.comp f) y hy
    have hm := congrArg (Submodule.map (map R (ε.comp f) ε f rfl)) h
    rw [Submodule.map_span, Submodule.map_span] at hm
    change Submodule.span A ((fun z => d S ε (f z)) ''
      (Ideal.span (Set.range y) : Set R)) = _
    simpa only [Set.image_image, ← Set.range_comp, map_d, Function.comp_def] using hm
  have hn : (PiRelationModule.saturation π (J.restrictScalars A)).map δ =
      Submodule.span A ((fun z => d S ε (f z)) ''
        {z | ∃ n : ℕ, π ^ n • z ∈ Ideal.span (Set.range y)}) := by
    rw [← Submodule.span_eq (PiRelationModule.saturation π (J.restrictScalars A)), Submodule.map_span]
    rfl
  have h := PiRelationModule.linear_span_sandwich π (J.restrictScalars A) δ
  rw [heq, hn] at h
  exact h

/-- Every identity basis retains the finite/saturated differential bounds. -/
theorem saturated_differential_coordinates (π : A) (ε : S →ₐ[A] A)
    (f : R →ₐ[A] S) {K I : Type*} (y : K → R)
    (hy : ∀ i, ε (f (y i)) = 0) (b : _root_.Module.Basis I A (Module S ε)) :
    let H := Submodule.span A (Set.range (fun i => b.repr (d S ε (f (y i)))))
    let N := Submodule.span A ((fun z => b.repr (d S ε (f z))) ''
      {z | ∃ n : ℕ, π ^ n • z ∈ Ideal.span (Set.range y)})
    H ≤ N ∧ N ≤ PiRelationModule.saturation π H := by
  have h := saturated_differential_sandwich π ε f y hy
  have hm := PiRelationModule.map_sandwich π _ _ b.repr.toLinearMap h
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, Set.image_image] at hm
  exact hm

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.LiteralDividedPresentation
open AffineEtaleReduction
attribute [local instance] Classical.propDecidable
universe u
variable {A E S R : Type u} [CommRing A] [CommRing E] [CommRing S] [CommRing R]
  [Algebra A E] [Algebra A S] [Algebra A R]
variable {ι ρ : Type*} {σ : Type} [Fintype ι] [Fintype ρ] [Fintype σ]
  [DecidableEq ρ] [DecidableEq σ]
variable (P : Algebra.SubmersivePresentation A E ι ρ) (π : A) (g : σ → E)
  (c : (σ ⊕ ρ) ↪ (σ ⊕ ι))
  (ε : AffineDilatation.Presentation A E π g →ₐ[A] A)
  (hε : IsUnit (ε (MvPolynomial.aeval (presentation P.toPresentation π g).val
    (bareMinor (presentation P.toPresentation π g) c))))
  (e : CompleteJacobianChart.Open (presentation P.toPresentation π g) c ≃ₐ[A] S)
  (coeff : R →ₐ[A] S) {K : Type*} (y : K → R) (x : K → E)

/-- Same-basis finite and entire saturated relation modules with the dual row law. -/
def RelationSandwichConclusion : Prop :=
  let η := CompleteJacobianChart.transportedCounit (presentation P.toPresentation π g) c ε hε e
  ∃ hc : ∀ r, ∃ z, c r = Sum.inr z,
    let b := blockBasis P π g c hc ε hε e
    let bold := oldBasis P π g c hc ε hε
    let H := Submodule.span A (Set.range (fun i => b.repr (IdentityDifferential.d _ η (coeff (y i)))))
    let N := Submodule.span A ((fun z => b.repr (IdentityDifferential.d _ η (coeff z))) ''
      {z | ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y)})
    let Rold := Submodule.span A (Set.range (fun i => bold.repr
      (IdentityDifferential.d E (oldCounit π g ε) (x i))))
    H ≤ N ∧ N ≤ PiRelationModule.saturation π H ∧
      Rold = H.map (π • PiRelationModule.dualDiagonal π) ∧
      Function.Injective (PiRelationModule.dualDiagonal π (I := σ) (J := OldCoordinate c))

variable [IsDomain A] (hπ : π ≠ 0)
variable {T : Type u} [CommRing T] [Algebra A T]
  (f : AffineDilatation.Presentation A E π g →ₐ[A] T) (ηT : T →ₐ[A] A)
  (hf : ηT.comp f = ε)

include hπ in
/-- Divided row factors and generator point values derive all coordinate bounds. -/
theorem relationSandwichConclusion
    (h : DividedJacobianConclusion P π g c ε hε e f ηT hf x (fun i => coeff (y i)))
    (hy : ∀ i, CompleteJacobianChart.transportedCounit _ c ε hε e (coeff (y i)) = 0) :
    RelationSandwichConclusion P π g c ε hε e coeff y x := by
  obtain ⟨_, hc, hcoord, _⟩ := h
  have hs := IdentityDifferential.saturated_differential_coordinates π _ coeff y hy
    (blockBasis P π g c hc ε hε e)
  exact ⟨hc, hs.1, hs.2, PiRelationModule.old_span_dual π _ _ hcoord,
    PiRelationModule.dualDiagonal_injective π hπ⟩

end LocalDensityMass.LiteralDividedPresentation
