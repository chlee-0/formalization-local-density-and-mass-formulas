import LocalDensityMass.Foundations.FlatDescent.TensorGeometricPointDetection

/-! Geometric idempotents descend uniquely after ANY extension of an algebraically
closed base field. Linear retraction/old-point nilpotence/nilradical lifting
supply the proof, with no reducedness, finite-degree or descent certificate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.GeometricIdempotent
universe u
variable {k K R : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [Algebra k R]

/-- Linear scalar contraction. It is not assumed to be multiplicative. -/
def contraction (ell : K →ₗ[k] k) : K ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap.comp
    (TensorProduct.map ell (LinearMap.id : R →ₗ[k] R))

theorem contraction_tmul (ell : K →ₗ[k] k) (a : K) (r : R) :
    contraction ell (a ⊗ₜ[k] r) = ell a • r := rfl

/-- ALL old rational point values retain the exact scalar contraction. -/
theorem contraction_point (ell : K →ₗ[k] k) (p : R →ₐ[k] k) (z : K ⊗[k] R) :
    p (contraction ell z) = ell (TensorGeometricPoint.evaluate p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [contraction_tmul, TensorGeometricPoint.evaluate_tmul, map_smul]
    change ell a * p r = ell (a * algebraMap k K (p r))
    rw [mul_comm]
    change p r • ell a = _
    rw [← map_smul]
    rw [Algebra.smul_def, mul_comm]

/-- Genuine idempotents in a field take exactly zero or one, in every characteristic. -/
theorem field_values {a : K} (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  have h : a * (a - 1) = 0 := by rw [mul_sub, mul_one, ha.eq, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- A contracted idempotent is idempotent modulo the nilradical;
linear contraction never supplies an unproved ring-map law. -/
theorem contraction_defect_nilpotent [IsAlgClosed k] [Algebra.FiniteType k R]
    (ell : K →ₗ[k] k) (hell : ell 1 = 1) (e : K ⊗[k] R) (he : IsIdempotentElem e) :
    IsNilpotent (contraction ell e * contraction ell e - contraction ell e) := by
  apply ComponentGeometricPoint.nilpotent_of_all_points_zero (K := k)
  intro p
  rw [map_sub, map_mul, contraction_point]
  rcases field_values (he.map (TensorGeometricPoint.evaluate p)) with h | h
  · rw [h, map_zero, mul_zero, sub_zero]
  · rw [h, hell, mul_one, sub_self]

/-- Every tensor idempotent has a unique idempotent preimage.
Only base algebraic closedness/finite type and arbitrary field extension are used. -/
theorem existsUnique [IsAlgClosed k] [Algebra.FiniteType k R]
    (e : K ⊗[k] R) (he : IsIdempotentElem e) :
    ∃! f : R, IsIdempotentElem f ∧
      Algebra.TensorProduct.includeRight (R := k) (A := K) f = e := by
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one k (show (1 : K) ≠ 0 from one_ne_zero)
  let r := contraction ell e
  let q := Ideal.Quotient.mk (nilradical R)
  have hn : IsNilpotent (r * r - r) := contraction_defect_nilpotent ell hell e he
  have hq : IsIdempotentElem (q r) := by
    change q r * q r = q r
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hn)
  have hker : ∀ x ∈ RingHom.ker q, IsNilpotent x := by
    intro x hx
    exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨f, hf, hfr⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent q hker (q r) ⟨r, rfl⟩ hq
  have hnr : IsNilpotent (f - r) := by
    apply mem_nilradical.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hfr, sub_self]
  have hpf (p : R →ₐ[k] k) : p f = p r := by
    have h := hnr.map p
    rw [isNilpotent_iff_eq_zero, map_sub, sub_eq_zero] at h
    exact h
  have hfe : Algebra.TensorProduct.includeRight (R := k) (A := K) f = e := by
    apply TensorGeometricPoint.idempotent_eq_of_points
      (hf.map Algebra.TensorProduct.includeRight) he
    intro p
    change TensorGeometricPoint.evaluate p (1 ⊗ₜ[k] f) = TensorGeometricPoint.evaluate p e
    rw [TensorGeometricPoint.evaluate_tmul, one_mul, hpf]
    change algebraMap k K (p (contraction ell e)) = _
    rw [contraction_point]
    rcases field_values (he.map (TensorGeometricPoint.evaluate p)) with h | h
    · rw [h, map_zero, map_zero]
    · rw [h, hell, map_one]
  refine ⟨f, ⟨hf, hfe⟩, ?_⟩
  intro g hg
  exact TensorFixedScalar.includeRight_injective (hg.2.trans hfe.symm)

/-- True bijection of the entire and extended idempotent sets. -/
def equivalence [IsAlgClosed k] [Algebra.FiniteType k R] :
    {f : R // IsIdempotentElem f} ≃ {e : K ⊗[k] R // IsIdempotentElem e} :=
  Equiv.ofBijective (fun f => ⟨Algebra.TensorProduct.includeRight f.val,
      f.property.map Algebra.TensorProduct.includeRight⟩)
    ⟨fun f g h => Subtype.ext (TensorFixedScalar.includeRight_injective (congrArg Subtype.val h)),
      fun e => by
        obtain ⟨f, hf, _⟩ := existsUnique e.val e.property
        exact ⟨⟨f, hf.1⟩, Subtype.ext hf.2⟩⟩

/-- Entire clopen-subset bijection is derived from idempotents. -/
def clopenEquivalence [IsAlgClosed k] [Algebra.FiniteType k R] :
    TopologicalSpace.Clopens (PrimeSpectrum R) ≃
      TopologicalSpace.Clopens (PrimeSpectrum (K ⊗[k] R)) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens (R := R)).toEquiv.symm.trans
    ((equivalence (k := k) (K := K) (R := R)).trans
      (PrimeSpectrum.isIdempotentElemEquivClopens (R := K ⊗[k] R)).toEquiv)

/-- ALL clopens retain the literal prime-comap preimage, not an abstract bijection. -/
theorem clopenEquivalence_toOpens [IsAlgClosed k] [Algebra.FiniteType k R]
    (U : TopologicalSpace.Clopens (PrimeSpectrum R)) :
    (clopenEquivalence (k := k) (K := K) U).toOpens =
      TopologicalSpace.Opens.comap
        ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom,
          PrimeSpectrum.continuous_comap _⟩ U.toOpens := by
  change PrimeSpectrum.basicOpen (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)
    (PrimeSpectrum.isIdempotentElemEquivClopens.symm U).val) = _
  rw [← PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm U, PrimeSpectrum.comap_basicOpen]
  rfl

/-- Every extended clopen has a UNIQUE clopen whose preimage it is. -/
theorem clopen_preimage_existsUnique [IsAlgClosed k] [Algebra.FiniteType k R]
    (V : TopologicalSpace.Clopens (PrimeSpectrum (K ⊗[k] R))) :
    ∃! U : TopologicalSpace.Clopens (PrimeSpectrum R),
      TopologicalSpace.Opens.comap
        ⟨PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom,
          PrimeSpectrum.continuous_comap _⟩ U.toOpens = V.toOpens := by
  obtain ⟨U, rfl⟩ := (clopenEquivalence (k := k) (K := K) (R := R)).surjective V
  refine ⟨U, (clopenEquivalence_toOpens (k := k) (K := K) U).symm, ?_⟩
  intro W hW
  apply (clopenEquivalence (k := k) (K := K) (R := R)).injective
  apply SetLike.coe_injective
  have h : (clopenEquivalence (k := k) (K := K) W).toOpens = (clopenEquivalence (k := k) (K := K) U).toOpens := by
    rw [clopenEquivalence_toOpens (k := k) (K := K) W]
    exact hW
  exact congrArg (fun O : TopologicalSpace.Opens (PrimeSpectrum (K ⊗[k] R)) => O.carrier) h

end LocalDensityMass.GeometricIdempotent
