import LocalDensityMass.Invariants.EtaleResidueCylinders
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-! The topology of the integral point tube in its fixed étale chart. -/

noncomputable section

open Filter IsLocalRing Topology

namespace LocalDensityMass.Manuscript.Section07

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [TopologicalSpace A]

/-- The affine point topology is induced by evaluating all elements of the
coordinate ring, with the product topology on the values. -/
def affineIntegralPointTopology : TopologicalSpace (B →ₐ[A] A) :=
  TopologicalSpace.induced (fun x : B →ₐ[A] A => fun b : B => x b) inferInstance

private theorem affineIntegralPointTopology_eq_generators
    [IsTopologicalRing A] {ι : Type u} (p : MvPolynomial ι A →ₐ[A] B)
    (hp : Function.Surjective p) :
    affineIntegralPointTopology (A := A) (B := B) =
      TopologicalSpace.induced (fun x : B →ₐ[A] A => fun j => x (p (MvPolynomial.X j)))
        inferInstance := by
  let g (x : B →ₐ[A] A) (j : ι) := x (p (MvPolynomial.X j))
  change affineIntegralPointTopology (A := A) (B := B) = TopologicalSpace.induced g _
  apply le_antisymm
  · letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
    rw [← continuous_iff_le_induced]
    apply continuous_pi
    intro j
    exact (continuous_apply (p (MvPolynomial.X j))).comp continuous_induced_dom
  · letI : TopologicalSpace (B →ₐ[A] A) := TopologicalSpace.induced g inferInstance
    unfold affineIntegralPointTopology
    rw [← continuous_iff_le_induced]
    apply continuous_pi
    intro b
    obtain ⟨q, rfl⟩ := hp b
    have h (x : B →ₐ[A] A) : x.comp p = MvPolynomial.aeval (g x) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [MvPolynomial.aeval_X]
      rfl
    have he : (fun x : B →ₐ[A] A => x (p q)) = fun x => MvPolynomial.eval (g x) q := by
      funext x
      exact AlgHom.congr_fun (h x) q
    rw [he]
    exact q.continuous_eval.comp continuous_induced_dom

private theorem adicCoordinate_nhdsBasis (I : Ideal A) (hI : IsAdic I) (a : A) :
    (𝓝 a).HasBasis (fun r : ℕ => 0 < r)
      (fun r => {b | Ideal.Quotient.mk (I ^ r) b = Ideal.Quotient.mk (I ^ r) a}) := by
  have h (r : ℕ) :
      (a + ·) '' (↑(I ^ r : Ideal A) : Set A) =
        {b | Ideal.Quotient.mk (I ^ r) b = Ideal.Quotient.mk (I ^ r) a} := by
    ext b
    simp only [Set.mem_image, Set.mem_ofPred_eq, Ideal.Quotient.eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      change c ∈ I ^ r at hc
      simpa only [add_sub_cancel_left] using hc
    · intro hb
      exact ⟨b - a, hb, by rw [add_comm a, sub_add_cancel]⟩
  have hbase := hI.hasBasis_nhds a
  simp only [h] at hbase
  refine hbase.to_hasBasis ?_ ?_
  · intro r _
    refine ⟨r + 1, Nat.succ_pos _, ?_⟩
    intro b hb
    exact Ideal.Quotient.eq.mpr
      (Ideal.pow_le_pow_right (I := I) (Nat.le_succ r) (Ideal.Quotient.eq.mp hb))
  · intro r _
    exact ⟨r, trivial, Set.Subset.rfl⟩

private theorem adicCoordinates_nhdsBasis {ι : Type u} [Fintype ι]
    (I : Ideal A) (hI : IsAdic I) (v : ι → A) :
    (𝓝 v).HasBasis (fun r : ℕ => 0 < r)
      (fun r => {w | ∀ j, Ideal.Quotient.mk (I ^ r) (w j) = Ideal.Quotient.mk (I ^ r) (v j)}) := by
  classical
  rw [nhds_pi]
  have h := Filter.hasBasis_pi_same_index (fun j => adicCoordinate_nhdsBasis I hI (v j))
    (fun s depths _ _ => by
      let r := Finset.univ.sup depths + 1
      refine ⟨r, Nat.succ_pos _, ?_⟩
      intro j _ w hw
      have hr : depths j ≤ r :=
        (Finset.le_sup (f := depths) (Finset.mem_univ j)).trans (Nat.le_succ _)
      exact Ideal.Quotient.eq.mpr
        (Ideal.pow_le_pow_right (I := I) hr (Ideal.Quotient.eq.mp hw)))
  refine h.to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ ⟨_, hr⟩
    exact ⟨r, hr, fun _ hw _ _ => hw _⟩
  · intro r hr
    exact ⟨⟨Set.univ, r⟩, ⟨Set.finite_univ, hr⟩, fun _ hw j => hw j (Set.mem_univ j)⟩

/-- Positive-depth reductions give a neighbourhood basis on the points of
the affine algebra with its evaluation topology. -/
theorem affineIntegralPoint_nhdsBasis [IsTopologicalRing A] [Algebra.FiniteType A B]
    (I : Ideal A) (hI : IsAdic I) (x : B →ₐ[A] A) :
    letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
    (𝓝 x).HasBasis (fun r : ℕ => 0 < r)
      (fun r => {y | (Ideal.Quotient.mkₐ A (I ^ r)).comp y =
        (Ideal.Quotient.mkₐ A (I ^ r)).comp x}) := by
  obtain ⟨ι, inst, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType A B)
  letI : Fintype ι := inst
  let g (y : B →ₐ[A] A) (j : ι) := y (p (MvPolynomial.X j))
  change (@nhds _ (affineIntegralPointTopology (A := A) (B := B)) x).HasBasis _ _
  rw [affineIntegralPointTopology_eq_generators p hp, nhds_induced]
  have h := (adicCoordinates_nhdsBasis I hI (g x)).comap g
  refine h.congr (fun _ => Iff.rfl) ?_
  intro r _
  ext y
  change (∀ j, Ideal.Quotient.mk (I ^ r) (g y j) = Ideal.Quotient.mk (I ^ r) (g x j)) ↔ _
  let red := Ideal.Quotient.mkₐ A (I ^ r)
  change _ ↔ red.comp y = red.comp x
  constructor
  · intro hxy
    have hcomp : (red.comp y).comp p = (red.comp x).comp p :=
      MvPolynomial.algHom_ext hxy
    apply AlgHom.ext
    intro b
    obtain ⟨q, rfl⟩ := hp b
    exact AlgHom.congr_fun hcomp q
  · intro hxy j
    exact AlgHom.congr_fun hxy (p (MvPolynomial.X j))

variable [IsLocalRing A] [IsTopologicalRing A] [Algebra.FiniteType A B]

/-- The very same étale coordinate equivalence is a homeomorphism on the
fixed residue tube with its affine point topology. -/
def awayChart_residueHomeomorph {ι : Type u} [Fintype ι] (f : B)
    (i : MvPolynomial ι A →ₐ[A] Localization.Away f)
    (he : letI : Algebra (MvPolynomial ι A) (Localization.Away f) := i.toAlgebra;
      Algebra.FormallyUnramified (MvPolynomial ι A) (Localization.Away f))
    (hA : IsAdic (maximalIdeal A))
    (I : Ideal A) (hI : I = maximalIdeal A ^ 1)
    (z : B →ₐ[A] A ⧸ I) (z' : Localization.Away f →ₐ[A] A ⧸ I)
    (hz : z'.comp (Algebra.algHom A B (Localization.Away f)) = z)
    (e : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} ≃
      {v : ι → A // ∀ j, Ideal.Quotient.mk I (v j) = z' (i (MvPolynomial.X j))})
    (heval : ∀ (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z})
      (y : Localization.Away f →ₐ[A] A),
      y.comp (Algebra.algHom A B (Localization.Away f)) = x.val →
      ∀ j, (e x).val j = y (i (MvPolynomial.X j))) :
    letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
    {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z} ≃ₜ
      {v : ι → A // ∀ j, Ideal.Quotient.mk I (v j) = z' (i (MvPolynomial.X j))} := by
  letI : TopologicalSpace (B →ₐ[A] A) := affineIntegralPointTopology
  let M := maximalIdeal A
  have sourceBasis (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A I).comp x = z}) :
      (𝓝 x).HasBasis (fun r : ℕ => 0 < r)
        (fun r => {y | (Ideal.Quotient.mkₐ A (M ^ r)).comp y.val =
          (Ideal.Quotient.mkₐ A (M ^ r)).comp x.val}) := by
    rw [nhds_subtype {a | (Ideal.Quotient.mkₐ A I).comp a = z} x]
    exact (affineIntegralPoint_nhdsBasis M hA x.val).comap Subtype.val
  have targetBasis (v : {v : ι → A // ∀ j,
      Ideal.Quotient.mk I (v j) = z' (i (MvPolynomial.X j))}) :
      (𝓝 v).HasBasis (fun r : ℕ => 0 < r)
        (fun r => {w | ∀ j, Ideal.Quotient.mk (M ^ r) (w.val j) =
          Ideal.Quotient.mk (M ^ r) (v.val j)}) := by
    rw [nhds_subtype {a : ι → A | ∀ j, Ideal.Quotient.mk I (a j) = z' (i (MvPolynomial.X j))} v]
    exact (adicCoordinates_nhdsBasis M hA v.val).comap Subtype.val
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · rw [continuous_iff_continuousAt]
    intro x
    apply ((sourceBasis x).tendsto_iff (targetBasis (e x))).2
    intro r hr
    exact ⟨r, hr, fun y hy =>
      (awayChart_depth_eq_iff f i he I hI z z' hz (fun a => (e a).val) heval
        r hr (M ^ r) rfl y x).1 hy⟩
  · rw [continuous_iff_continuousAt]
    intro v
    apply ((targetBasis v).tendsto_iff (sourceBasis (e.symm v))).2
    intro r hr
    refine ⟨r, hr, fun w hw => ?_⟩
    apply (awayChart_depth_eq_iff f i he I hI z z' hz (fun a => (e a).val) heval
      r hr (M ^ r) rfl (e.symm w) (e.symm v)).2
    change (∀ j, Ideal.Quotient.mk (M ^ r) (w.val j) =
      Ideal.Quotient.mk (M ^ r) (v.val j)) at hw
    simpa only [Equiv.apply_symm_apply] using hw

end LocalDensityMass.Manuscript.Section07
