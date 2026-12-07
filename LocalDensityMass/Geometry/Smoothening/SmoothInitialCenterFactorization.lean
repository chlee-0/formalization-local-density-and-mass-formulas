import LocalDensityMass.Geometry.Smoothening.SmoothAffineChainFactorization

/-! Smooth affine tests at the FIRST specialized h full centre.
Finite étale whole points and constructed finite residue realizations
kill every centre equation. Test-fibre reducedness gives scheme-theoretic containment and the unique saturated factor, retaining the
initial generators and closure comparison. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
open IsLocalRing
universe u
variable {A S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
variable {n : ℕ} (H : Matrix (Fin n) (Fin n) A)
  (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (k : Type u) [Field k] [Algebra A k] [Fintype k]
  (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance closureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance residueScalars : Algebra k (AlgebraicClosure k) := AlgebraicClosure.instAlgebra k
local instance closureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance residueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance smoothInitialCoordinateCommRing : CommRing (CoordinateRing H F) := Ideal.Quotient.commRing _

include hk in
omit [Finite (ResidueField A)] [IsFractionRing A F] [Fintype k] in
/-- Entire first full-centre ideal vanishes at every smooth-test point of the
whole mapped-maximal quotient of ANY finite étale target, including products/zero. -/
theorem integralIdeal_le_smoothQuotientPoint_kernel
    {O : Type u} [CommRing O] [Algebra A O] [Module.Finite A O] [Algebra.Etale A O]
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S)
    (x : S →ₐ[A] O ⧸ (maximalIdeal A).map (algebraMap A O)) :
    integralIdeal H F k (AlgebraicClosure k) ≤ RingHom.ker (x.comp φ).toRingHom := by
  obtain ⟨g, hg⟩ := SmoothEtalePointLifting.exists_quotient_lift x
  let q := Ideal.Quotient.mkₐ A ((maximalIdeal A).map (algebraMap A O))
  have hc := etale_centerCondition H F π hπ hk (⟨g.comp φ⟩ : Point H F O)
  have hi : integralIdeal H F k (AlgebraicClosure k) ≤
      RingHom.ker (q.comp (g.comp φ)).toRingHom := by
    rw [← generators_span H F k (AlgebraicClosure k)]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hc j
  intro r hr
  have h := hi hr
  change q (g (φ r)) = 0 at h
  have he := AlgHom.congr_fun hg (φ r)
  change q (g (φ r)) = x (φ r) at he
  exact he.symm.trans h

include hk in
omit [IsFractionRing A F] [Fintype k] in
/-- Every finite canonical residue extension is realized internally, so all its
smooth-test points kill the same specialized full-centre ideal. -/
theorem integralIdeal_le_smoothFiniteFieldPoint_kernel
    (E : Type u) [Field E] [Algebra (ResidueField A) E]
    [FiniteDimensional (ResidueField A) E] [Algebra A E]
    [IsScalarTower A (ResidueField A) E]
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S) (x : S →ₐ[A] E) :
    integralIdeal H F k (AlgebraicClosure k) ≤ RingHom.ker (x.comp φ).toRingHom := by
  obtain ⟨p, hp, hf, he, ρ, hs, hker⟩ :=
    MonicResidueEtaleLift.exists_finite_residue_realization (A := A) E
  letI := hf
  letI := he
  let J := (maximalIdeal A).map (algebraMap A (AdjoinRoot p))
  let e : (AdjoinRoot p ⧸ J) ≃ₐ[A] E := by
    change (AdjoinRoot p ⧸ (maximalIdeal A).map (algebraMap A (AdjoinRoot p))) ≃ₐ[A] E
    rw [← hker]
    exact Ideal.quotientKerAlgEquivOfSurjective hs
  have hi := integralIdeal_le_smoothQuotientPoint_kernel H F k hk π hπ φ
    (e.symm.toAlgHom.comp x)
  intro r hr
  have h := hi hr
  change e.symm (x (φ r)) = 0 at h
  exact e.symm.injective (h.trans (map_zero e.symm).symm)

include hk in
omit [IsFractionRing A F] [Fintype k] in
/-- All maximal test-fibre points detect the first full-centre equations;
the same reduced test fibre kills their nilpotence. -/
theorem integralEquation_smoothSpecialFiber_zero
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S)
    {r : CoordinateRing H F} (hr : r ∈ integralIdeal H F k (AlgebraicClosure k)) :
    (1 ⊗ₜ[A] φ r : ResidueField A ⊗[A] S) = 0 := by
  let T := ResidueField A ⊗[A] S
  letI : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ResidueField A)
  letI : IsReduced T := SmoothTestCenterFactorization.specialFiber_reduced
  have hz : (1 ⊗ₜ[A] φ r : T) ∈ (⊥ : Ideal T).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    intro m hm
    letI : m.IsMaximal := hm.2
    let E := T ⧸ m
    letI : Field E := Ideal.Quotient.field m
    letI : Module.Finite (ResidueField A) E :=
      finite_of_finite_type_of_isJacobsonRing (ResidueField A) E
    let x : S →ₐ[A] E := ((Ideal.Quotient.mkₐ (ResidueField A) m).restrictScalars A).comp
      Algebra.TensorProduct.includeRight
    have h := integralIdeal_le_smoothFiniteFieldPoint_kernel H F k hk E π hπ φ x hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨m, hm⟩ := hz
  exact (show IsNilpotent (1 ⊗ₜ[A] φ r : T) from ⟨m, Ideal.mem_bot.mp hm⟩).eq_zero

include hk in
omit [IsFractionRing A F] [Fintype k] in
/-- Entire first specialized full-centre containment in the test (π) ideal. -/
theorem integralIdeal_smooth_map_le_uniformizer
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S) :
    (integralIdeal H F k (AlgebraicClosure k)).map φ.toRingHom ≤
      Ideal.span ({algebraMap A S π} : Set S) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  letI : Algebra S (ResidueField A ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  rw [← ScalarReductionKernel.kernel_eq_span A (ResidueField A) S residue_surjective π
    (ker_residue.trans hπ.maximalIdeal_eq)]
  exact integralEquation_smoothSpecialFiber_zero H F k hk π hπ φ hr

include hk in
omit [IsFractionRing A F] [Fintype k] in
/-- Same FIRST generator family has smooth affine-test divisions. -/
theorem smoothTest_centerCondition
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S) :
    AffineDilatation.CenterCondition A (CoordinateRing H F) π
      (generators H F k (AlgebraicClosure k)) φ := by
  intro j
  apply Ideal.mem_span_singleton.mp
  have hr := generators_span H F k (AlgebraicClosure k) ▸
    Ideal.subset_span (Set.mem_range_self j)
  exact integralIdeal_smooth_map_le_uniformizer H F k hk π hπ φ
    (Ideal.mem_map_of_mem φ.toRingHom hr)

include hk in
omit [Fintype k] in
/-- Smooth affine tests factor uniquely through the same first saturated
centre, retaining its generators/comparison, with no certificate. -/
theorem existsUnique_smoothTest_lift
    (π : A) (hπ : Irreducible π) (φ : CoordinateRing H F →ₐ[A] S) :
    ∃! g : Ring H F k (AlgebraicClosure k) π →ₐ[A] S,
      g.comp (AffineDilatation.comparison A F (CoordinateRing H F) π
        (generators H F k (AlgebraicClosure k))) = φ :=
  AffineDilatation.existsUnique_lift_of_flat A F _ π _ hπ.ne_zero φ
    (smoothTest_centerCondition H F k hk π hπ φ)

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
