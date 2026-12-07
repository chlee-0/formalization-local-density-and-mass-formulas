import LocalDensityMass.Geometry.Smoothening.SmoothFiniteResiduePointLifting

/-! Closed-point detection in the smooth-test special fibre. All finite
residue extensions are realized internally; Jacobson detection therefore proves
nilpotence of every full centre equation. Reducedness of the smooth test fibre
is not assumed or inferred here, so scheme-theoretic containment remains open. -/
noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.SmoothTestFiberNilpotence
open IsLocalRing AffineEtaleReduction
universe u
variable {A S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
  [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S] [Algebra.FiniteType A S]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
  [GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]
  (hk : RingHom.ker (algebraMap A k) = maximalIdeal A)
local instance closureScalars : Algebra A (AlgebraicClosure k) :=
  ((algebraMap k (AlgebraicClosure k)).comp (algebraMap A k)).toAlgebra
local instance closureAction : SMul A (AlgebraicClosure k) := Algebra.toSMul
local instance residueAction : SMul k (AlgebraicClosure k) := Algebra.toSMul
local instance closureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

include hk in
/-- Every full-centre equation is nilpotent in the test special fibre.
All maximal residue fields are finite by Zariski's lemma and are realized by
the constructed finite étale algebras. No point-separation certificate. -/
theorem integralEquation_specialFiber_nilpotent (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S) {r : R}
    (hr : r ∈ Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)) :
    IsNilpotent (1 ⊗ₜ[A] φ r : ResidueField A ⊗[A] S) := by
  let T := ResidueField A ⊗[A] S
  let z : T := 1 ⊗ₜ[A] φ r
  letI : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ResidueField A)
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
    have h := SmoothFiniteResiduePointLifting.integralIdeal_le_finiteFieldPoint_kernel
      E R k hk π hπ φ x hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨m, hm⟩ := hz
  exact ⟨m, Ideal.mem_bot.mp hm⟩

include hk in
/-- Exact integral radical containment follows through the proved literal scalar
kernel; no reducedness or target flatness is needed for this weaker conclusion. -/
theorem integralIdeal_map_le_uniformizer_radical (π : A) (hπ : Irreducible π)
    (φ : R →ₐ[A] S) :
    (Dilatation.integralIdeal (A := A) R k (AlgebraicClosure k)).map φ.toRingHom ≤
      (Ideal.span ({algebraMap A S π} : Set S)).radical := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  obtain ⟨m, hm⟩ := integralEquation_specialFiber_nilpotent R k hk π hπ φ hr
  apply Ideal.mem_radical_iff.mpr
  refine ⟨m, ?_⟩
  letI : Algebra S (ResidueField A ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  rw [← ScalarReductionKernel.kernel_eq_span A (ResidueField A) S residue_surjective π
    (ker_residue.trans hπ.maximalIdeal_eq)]
  change algebraMap S (ResidueField A ⊗[A] S) ((φ r) ^ m) = 0
  rw [map_pow]
  exact hm

include hk in
/-- CONDITIONAL exact centre containment: the remaining hypothesis is reducedness
of the same smooth TEST fibre, not reducedness/smoothness of an ambient group. -/
theorem centerCondition_of_reducedFiber [IsReduced (ResidueField A ⊗[A] S)]
    (π : A) (hπ : Irreducible π) (φ : R →ₐ[A] S) :
    AffineDilatation.CenterCondition A R π
      (Dilatation.generators (A := A) R k (AlgebraicClosure k)) φ := by
  intro j
  have hr := Dilatation.generators_span (A := A) R k (AlgebraicClosure k) ▸
    Ideal.subset_span (Set.mem_range_self j)
  have hz := (integralEquation_specialFiber_nilpotent R k hk π hπ φ hr).eq_zero
  letI : Algebra S (ResidueField A ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
  apply Ideal.mem_span_singleton.mp
  rw [← ScalarReductionKernel.kernel_eq_span A (ResidueField A) S residue_surjective π
    (ker_residue.trans hπ.maximalIdeal_eq)]
  exact hz

include hk in
/-- CONDITIONAL unique affine smooth-test factorization at the saturated
full-centre step. Smooth supplies flatness. The exact TEST-fibre reducedness
hypothesis remains explicit and is not a promoted source permissibility theorem. -/
theorem existsUnique_dilatation_lift_of_reducedFiber
    [Algebra.Smooth A S] [IsReduced (ResidueField A ⊗[A] S)]
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (π : A) (hπ : Irreducible π) (φ : R →ₐ[A] S) :
    ∃! g : Dilatation.Ring (A := A) R F k (AlgebraicClosure k) π →ₐ[A] S,
      g.comp (AffineDilatation.comparison A F R π
        (Dilatation.generators (A := A) R k (AlgebraicClosure k))) = φ :=
  AffineDilatation.existsUnique_lift_of_flat A F R π _ hπ.ne_zero φ
    (centerCondition_of_reducedFiber R k hk π hπ φ)

end LocalDensityMass.SmoothTestFiberNilpotence

namespace LocalDensityMass.BasedLattice
open IsLocalRing AffineEtaleReduction
universe u
variable {A F κ S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Every stage has set-theoretic smooth-test special-fibre centre
containment: every entire centre equation is nilpotent after scalar change.
Reduced-fibre elimination and all-scheme unique factorization are separate. -/
theorem geometricDilatationStage_centerEquation_specialFiber_nilpotent
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (φ : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ r ∈ Dilatation.integralIdeal (A := A) (L.geometricDilatationStage D m).carrier κ (AlgebraicClosure κ),
      IsNilpotent (1 ⊗ₜ[A] φ r : ResidueField A ⊗[A] S) := by
  letI := D.residueField_finite
  letI : Algebra A κ := D.reduction.toAlgebra
  intro r hr
  exact SmoothTestFiberNilpotence.integralEquation_specialFiber_nilpotent
    (L.geometricDilatationStage D m).carrier κ
    (D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm)
    D.uniformizer D.uniformizer_irreducible φ hr

end LocalDensityMass.BasedLattice
