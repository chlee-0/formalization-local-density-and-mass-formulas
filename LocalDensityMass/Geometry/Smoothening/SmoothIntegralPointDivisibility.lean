import LocalDensityMass.Geometry.Smoothening.SmoothTestCenterFactorization

/-! Uniformizer-power divisibility detected by local finite étale integral
points of a smooth algebra. The test rings and full lifts are constructed from
closed residue points; cancellation uses flatness, not a domain assumption on
the receiving algebra. This is the coefficient-detection comparison for universal
preservation of the unsaturated canonical lattices. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.SmoothIntegralPointDivisibility
open IsLocalRing Polynomial
universe u
variable {A S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Every finite residue point has a full lift in an LOCAL finite étale algebra, with the exact reduction kernel. -/
theorem exists_local_finite_etale_point_lift (E : Type u) [Field E]
    [Algebra (ResidueField A) E] [FiniteDimensional (ResidueField A) E]
    [Algebra A E] [IsScalarTower A (ResidueField A) E] (x : S →ₐ[A] E) :
    ∃ p : A[X], p.Monic ∧ Module.Finite A (AdjoinRoot p) ∧
      Algebra.Etale A (AdjoinRoot p) ∧ IsLocalRing (AdjoinRoot p) ∧
      ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
        RingHom.ker ρ.toRingHom = (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) ∧
        ∃ g : S →ₐ[A] AdjoinRoot p, ρ.comp g = x := by
  obtain ⟨p, hp, hf, he, ρ, hs, hk, g, hg⟩ :=
    SmoothFiniteResiduePointLifting.exists_finite_etale_point_lift E x
  letI := hf
  letI := he
  letI : IsAdicComplete ((maximalIdeal A).map (algebraMap A (AdjoinRoot p)))
      (AdjoinRoot p) := MonicResidueEtaleLift.monic_complete p hp
  have hl : IsLocalRing (AdjoinRoot p) :=
    FiniteEtaleDecomposition.local_of_field_map ρ.toRingHom hs
      (hk ▸ (HenselianRing.jac (R := AdjoinRoot p)
        (I := (maximalIdeal A).map (algebraMap A (AdjoinRoot p)))).trans_eq
          (Ideal.jacobson_bot (R := AdjoinRoot p)).symm)
  exact ⟨p, hp, hf, he, hl, ρ, hs, hk, g, hg⟩

/-- Divisibility at all local finite étale integral points forces zero
in the same smooth special fibre. No point-separation premise is supplied. -/
theorem specialFiber_zero (π : A) (hπ : Irreducible π) (f : S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O), algebraMap A O π ∣ g f) :
    (1 ⊗ₜ[A] f : ResidueField A ⊗[A] S) = 0 := by
  let T := ResidueField A ⊗[A] S
  let z : T := 1 ⊗ₜ[A] f
  letI : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ResidueField A)
  letI : IsReduced T := SmoothTestCenterFactorization.specialFiber_reduced
  have hz : z ∈ (⊥ : Ideal T).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro m hm
    letI : m.IsMaximal := hm.2
    let E := T ⧸ m
    letI : Field E := Ideal.Quotient.field m
    letI : Module.Finite (ResidueField A) E :=
      finite_of_finite_type_of_isJacobsonRing (ResidueField A) E
    let x : S →ₐ[A] E := ((Ideal.Quotient.mkₐ (ResidueField A) m).restrictScalars A).comp
      Algebra.TensorProduct.includeRight
    obtain ⟨p, hp, hf, he, hl, ρ, hs, hk, g, hg⟩ :=
      exists_local_finite_etale_point_lift E x
    letI := hf
    letI := he
    letI := hl
    obtain ⟨b, hb⟩ := h (AdjoinRoot p) g
    have hρπ : ρ (algebraMap A (AdjoinRoot p) π) = 0 := by
      change algebraMap A (AdjoinRoot p) π ∈ RingHom.ker ρ.toRingHom
      rw [hk]
      apply Ideal.mem_map_of_mem
      rw [hπ.maximalIdeal_eq]
      exact Ideal.subset_span (Set.mem_singleton π)
    have hx : x f = 0 := by
      rw [← hg]
      change ρ (g f) = 0
      rw [hb, map_mul, hρπ, zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨k, hk⟩ := hz
  exact (show IsNilpotent z from ⟨k, Ideal.mem_bot.mp hk⟩).eq_zero

/-- The scalar-reduction kernel converts point detection into uniformizer divisibility, without replacing the coefficient ideal by a radical. -/
theorem dvd_of_points (π : A) (hπ : Irreducible π) (f : S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O), algebraMap A O π ∣ g f) :
    algebraMap A S π ∣ f := by
  apply Ideal.mem_span_singleton.mp
  letI : Algebra S (ResidueField A ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  rw [← ScalarReductionKernel.kernel_eq_span A (ResidueField A) S residue_surjective π
    (ker_residue.trans hπ.maximalIdeal_eq)]
  exact specialFiber_zero π hπ f h

/-- All powers are detected by the same local finite étale tests. The
induction cancels a regular base scalar on flat test algebras. No inverse two,
receiving-domain or coefficient-saturation hypothesis is used. -/
theorem pow_dvd_of_points (π : A) (hπ : Irreducible π) (a : ℕ) (f : S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
        (algebraMap A O π) ^ a ∣ g f) :
    (algebraMap A S π) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    have hd : algebraMap A S π ∣ f := dvd_of_points π hπ f (by
      intro O _ _ _ _ _ g
      exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero a)) (h O g))
    obtain ⟨b, hb⟩ := hd
    have htest : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
        [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
          (algebraMap A O π) ^ a ∣ g b := by
      intro O _ _ _ _ _ g
      obtain ⟨c, hc⟩ := h O g
      refine ⟨c, ?_⟩
      have he : algebraMap A O π * g b = algebraMap A O π *
          ((algebraMap A O π) ^ a * c) := by
        simpa only [hb, map_mul, AlgHom.commutes, pow_succ', mul_assoc] using hc
      have hr : IsSMulRegular O π :=
        Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hπ.ne_zero)
      exact hr (by simpa only [Algebra.smul_def] using he)
    obtain ⟨c, hc⟩ := ih b htest
    exact ⟨c, by rw [hb, hc, pow_succ', mul_assoc]⟩

/-- Every nonzero base scalar has the same exact divisibility test. Its DVR
unit factor is constructed from the scalar, not supplied as data. -/
theorem scalar_dvd_of_points (d : A) (hd : d ≠ 0) (f : S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O), algebraMap A O d ∣ g f) :
    algebraMap A S d ∣ f := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨a, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hπ
  have hpow : (algebraMap A S π) ^ a ∣ f := pow_dvd_of_points π hπ a f (by
    intro O _ _ _ _ _ g
    apply dvd_trans _ (h O g)
    rw [hu, map_mul, map_pow]
    exact dvd_mul_left _ _)
  obtain ⟨c, hc⟩ := hpow
  refine ⟨algebraMap A S (↑u⁻¹ : A) * c, ?_⟩
  rw [hc, hu, map_mul, map_pow]
  have hi : algebraMap A S (↑u : A) * algebraMap A S (↑u⁻¹ : A) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc
    (algebraMap A S π) ^ a * c =
        (algebraMap A S π) ^ a * (1 * c) := by rw [one_mul]
    _ = (algebraMap A S (↑u : A) * (algebraMap A S π) ^ a) *
        (algebraMap A S (↑u⁻¹ : A) * c) := by rw [← hi]; ring

/-- Exact membership in a full-rank matrix image is detected by the same
integral points. The conclusion is the image, without saturation. -/
theorem matrix_range_of_points {n : ℕ} (W : Matrix (Fin n) (Fin n) A)
    (hW : W.det ≠ 0) (v : Fin n → S)
    (h : ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
      [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
        ∃ w : Fin n → O, (W.map (algebraMap A O)) *ᵥ w = fun k => g (v k)) :
    ∃ w : Fin n → S, (W.map (algebraMap A S)) *ᵥ w = v := by
  classical
  let C := W.map (algebraMap A S)
  have hd : ∀ k, algebraMap A S W.det ∣ (C.adjugate *ᵥ v) k := by
    intro k
    apply scalar_dvd_of_points W.det hW
    intro O _ _ _ _ _ g
    obtain ⟨w, hw⟩ := h O g
    have he : g ((C.adjugate *ᵥ v) k) = algebraMap A O W.det * w k := by
      have hc : C.adjugate.map g.toRingHom = W.adjugate.map (algebraMap A O) := by
        have ha : C.adjugate = W.adjugate.map (algebraMap A S) :=
          ((algebraMap A S).map_adjugate W).symm
        rw [ha]
        ext i j
        exact g.commutes _
      have hm : g ((C.adjugate *ᵥ v) k) =
          ((W.adjugate.map (algebraMap A O)) *ᵥ (fun i => g (v i))) k := by
        have hm := g.toRingHom.map_mulVec C.adjugate v k
        simp only [hc, Function.comp_def] at hm
        exact hm
      have ha : W.adjugate.map (algebraMap A O) = (W.map (algebraMap A O)).adjugate :=
        (algebraMap A O).map_adjugate W
      rw [hm, ha, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      change (W.map (algebraMap A O)).det * w k = algebraMap A O W.det * w k
      exact congrArg (fun d : O => d * w k) ((algebraMap A O).map_det W).symm
    exact ⟨w k, he⟩
  choose w hw using hd
  have hh : C.adjugate *ᵥ v = algebraMap A S W.det • w := funext hw
  have he : algebraMap A S W.det • (C *ᵥ w) = algebraMap A S W.det • v := by
    rw [← Matrix.mulVec_smul, ← hh, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 1
    exact ((algebraMap A S).map_det W).symm
  refine ⟨w, funext fun k => ?_⟩
  have hr : IsSMulRegular S W.det :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hW)
  apply hr
  simp only [Algebra.smul_def]
  have hek := congrFun he k
  simp only [Pi.smul_apply, smul_eq_mul] at hek
  exact hek

/-- Exact, bidirectional coefficient criterion on the smooth algebra. -/
theorem pow_dvd_iff_points (π : A) (hπ : Irreducible π) (a : ℕ) (f : S) :
    (algebraMap A S π) ^ a ∣ f ↔
      ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
        [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
          (algebraMap A O π) ^ a ∣ g f := by
  constructor
  · intro h O _ _ _ _ _ g
    simpa only [map_pow, AlgHom.commutes] using map_dvd g h
  · exact pow_dvd_of_points π hπ a f

/-- Exact image criterion, retaining both and receiving coefficients. -/
theorem matrix_range_iff_points {n : ℕ} (W : Matrix (Fin n) (Fin n) A)
    (hW : W.det ≠ 0) (v : Fin n → S) :
    (∃ w : Fin n → S, (W.map (algebraMap A S)) *ᵥ w = v) ↔
      ∀ (O : Type u) [CommRing O] [Algebra A O] [Module.Finite A O]
        [Algebra.Etale A O] [IsLocalRing O] (g : S →ₐ[A] O),
          ∃ w : Fin n → O, (W.map (algebraMap A O)) *ᵥ w = fun k => g (v k) := by
  constructor
  · rintro ⟨w, hw⟩ O _ _ _ _ _ g
    refine ⟨fun k => g (w k), ?_⟩
    have hc : (W.map (algebraMap A S)).map g.toRingHom = W.map (algebraMap A O) := by
      ext i j
      exact g.commutes _
    apply _root_.funext
    intro k
    have he := (g.toRingHom.map_mulVec (W.map (algebraMap A S)) w k).symm
    simp only [hc, hw, Function.comp_def] at he
    exact he
  · exact matrix_range_of_points W hW v

end LocalDensityMass.SmoothIntegralPointDivisibility
