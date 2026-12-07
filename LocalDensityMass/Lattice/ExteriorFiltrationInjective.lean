import LocalDensityMass.Geometry.Kernel.Unipotence.ExteriorFiltrationKernel
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-! The contraction form of the component comparison in
`lem:N-exterior-filtration`, using the same lattices, quotients and scalars as
the exterior filtration. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

section Contraction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def contractionBilinear (h : M →ₗ[R] R) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun a b => h a • b - h b • a)
    (by intro a a' b; simp only [map_add, add_smul, smul_add]; abel)
    (by intro c a b; simp [smul_sub, smul_smul, mul_comm])
    (by intro a b b'; simp only [map_add, add_smul, smul_add]; abel)
    (by intro c a b; simp [smul_sub, smul_smul, mul_comm])

private def contractionAlternating (h : M →ₗ[R] R) : M [⋀^Fin 2]→ₗ[R] M := by
  let B := contractionBilinear h
  refine { toFun := fun v => B (v 0) (v 1)
           map_update_add' := ?_
           map_update_smul' := ?_
           map_eq_zero_of_eq' := ?_ }
  · let decEqFin : DecidableEq (Fin 2) := inferInstance
    intro hDec v j x y
    have hdec : hDec = decEqFin := Subsingleton.elim _ _
    subst hDec
    fin_cases j <;> simp [map_add, LinearMap.add_apply]
  · let decEqFin : DecidableEq (Fin 2) := inferInstance
    intro hDec v j a x
    have hdec : hDec = decEqFin := Subsingleton.elim _ _
    subst hDec
    fin_cases j <;> simp [map_smul, LinearMap.smul_apply]
  · intro v j k h' hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · change v (0 : Fin 2) = v 1 at h'
      change h (v 0) • v 1 - h (v 1) • v 0 = 0
      simp only [h', sub_self]
    · change v (1 : Fin 2) = v 0 at h'
      change h (v 0) • v 1 - h (v 1) • v 0 = 0
      simp only [h', sub_self]
    · exact (hjk rfl).elim

/-- The component comparison, expressed as contraction. -/
def exteriorContraction (h : M →ₗ[R] R) : (⋀[R]^2 M) →ₗ[R] M :=
  exteriorPower.alternatingMapLinearEquiv (contractionAlternating h)

theorem exteriorContraction_ιMulti (h : M →ₗ[R] R) (a b : M) :
    exteriorContraction h (exteriorPower.ιMulti R 2 ![a, b]) =
      h a • b - h b • a :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (contractionAlternating h) _

end Contraction

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup
local notation "π" => D.uniformizer
local notation "φ" => algebraMap A F
local notation "V" => (Fin n → F)
local notation "W" => (⋀[F]^2 V)

/-- The canonical norm lattices obey every iterated scaling inclusion. -/
theorem pow_smul_mem_normLattice {j i : ℕ} (hji : j ≤ i) {b : Fin n → A}
    (hb : b ∈ L.normLattice π j) : π ^ (i-j) • b ∈ L.normLattice π i := by
  induction i, hji using Nat.le_induction with
  | base => simpa using hb
  | succ i hji ih =>
    have h := L.normLattice_pi_smul_mem D i ih
    simpa only [show i+1-j = (i-j)+1 by omega, pow_succ', mul_smul] using h

private def integralVector : (Fin n → A) →ₗ[A] V where
  toFun x := fun k => φ (x k)
  map_add' x y := by ext k; simp
  map_smul' a x := by ext k; simp [Algebra.smul_def]

private theorem integralVector_injective : Function.Injective (integralVector (A := A) (F := F) (n := n)) := by
  intro x y h
  ext k
  apply IsFractionRing.injective A F
  exact congrFun h k

private theorem integralVector_smul (a : A) (x : Fin n → A) :
    integralVector (F := F) (a • x) = φ a • integralVector (F := F) x := by
  ext k
  simp [integralVector, map_mul, Algebra.smul_def]

private def coordinateFunctional {S : Type*} [CommRing S] (c : Fin n → S) :
    (Fin n → S) →ₗ[S] S where
  toFun x := ∑ k, c k * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem functional_coordinates {S : Type*} [CommRing S]
    (f : (Fin n → S) →ₗ[S] S) (x : Fin n → S) :
    (∑ k, f (Pi.single k 1) * x k) = f x := by
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin n → S) := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
      ((Pi.basisFun S (Fin n)).sum_repr x).symm
  calc
    (∑ k, f (Pi.single k 1) * x k) = ∑ k, x k * f (Pi.single k 1) := by
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = f (∑ k, x k • (Pi.single k 1 : Fin n → S)) := by simp
    _ = f x := by rw [← hx]

private def extendedFunctional (f : (Fin n → A) →ₗ[A] A) : V →ₗ[F] F :=
  coordinateFunctional (fun k => φ (f (Pi.single k 1)))

private theorem extendedFunctional_integral (f : (Fin n → A) →ₗ[A] A) (a : Fin n → A) :
    extendedFunctional (F := F) f (integralVector (F := F) a) = φ (f a) := by
  change (∑ k, φ (f (Pi.single k 1)) * φ (a k)) = φ (f a)
  rw [← functional_coordinates f a, map_sum]
  simp only [map_mul]

private theorem uniformizer_field_ne_zero : φ π ≠ 0 := by
  intro h
  exact D.uniformizer_irreducible.ne_zero
    ((IsFractionRing.injective A F) (by simpa using h))

private theorem scale_cancel (i : ℕ) : φ π ^ i * (φ π)⁻¹ ^ i = 1 := by
  simp [← mul_pow, uniformizer_field_ne_zero D]

private theorem scale_change {j i : ℕ} (hji : j ≤ i) :
    (φ π)⁻¹ ^ i * φ π ^ (i-j) = (φ π)⁻¹ ^ j := by
  have hi : i = j + (i-j) := by omega
  calc
    (φ π)⁻¹ ^ i * φ π ^ (i-j) =
        ((φ π)⁻¹ ^ j * (φ π)⁻¹ ^ (i-j)) * φ π ^ (i-j) := by
      rw [← pow_add, ← hi]
    _ = (φ π)⁻¹ ^ j := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (uniformizer_field_ne_zero D),
        one_pow, mul_one]

private def scaledIntegralVector (i : ℕ) : (Fin n → A) →ₗ[A] V where
  toFun b := (φ π)⁻¹ ^ i • integralVector (F := F) b
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by
    rw [(integralVector (A:=A) (F:=F) (n:=n)).map_smul]
    exact smul_comm ((φ π)⁻¹ ^ i) a (integralVector (F:=F) x)

private def contractedLattice (i : ℕ) : Submodule A V :=
  (L.normLattice π i).map (scaledIntegralVector D i)

/-- Contraction sends the J_(≤i) into π^(-i) B_i. -/
theorem exteriorContraction_exteriorFiltration_mem (i : ℕ)
    (f : (Fin n → A) →ₗ[A] A) {z : W} (hz : z ∈ L.exteriorFiltration D i) :
    ∃ b ∈ L.normLattice π i,
      exteriorContraction (extendedFunctional (F := F) f) z =
        (φ π)⁻¹ ^ i • integralVector (F := F) b := by
  have hle : L.exteriorFiltration D i ≤
      (L.contractedLattice D i).comap
        ((exteriorContraction (extendedFunctional (F := F) f)).restrictScalars A) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    let c : Fin n → A := f a • b.val - f b • a.val
    have hc : c ∈ L.normLattice π j :=
      (L.normLattice π j).sub_mem
        ((L.normLattice π j).smul_mem _ b.property)
        ((L.normLattice π j).smul_mem _ a.property)
    have he : (φ π)⁻¹ ^ i • integralVector (F := F) (π ^ (i-j) • c) =
        exteriorContraction (extendedFunctional (F := F) f)
          ((φ π)⁻¹ ^ j • exteriorPower.ιMulti F 2
            ![integralVector (F := F) a.val, integralVector (F := F) b.val]) := by
      rw [(exteriorContraction (extendedFunctional (F := F) f)).map_smul,
        exteriorContraction_ιMulti, extendedFunctional_integral,
        extendedFunctional_integral, integralVector_smul, map_pow,
        smul_smul, scale_change D hji]
      simp only [c, map_sub, integralVector_smul, smul_sub]
    exact ⟨π ^ (i-j) • c, L.pow_smul_mem_normLattice D hji hc, he⟩
  obtain ⟨b, hb, he⟩ := hle hz
  exact ⟨b, hb, he.symm⟩

private theorem normStep_scalar (i : ℕ) (a : A) (x : L.NormStepQuotient D i) :
    letI := L.normStepModule D i; D.reduction a • x = a • x :=
  ResidueScalars.module_map_smul D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i)) a x

private theorem exteriorStep_scalar (i : ℕ) (a : A) (x : L.ExteriorStepQuotient D i) :
    letI := L.exteriorStepModule D i; D.reduction a • x = a • x :=
  ResidueScalars.module_map_smul D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.exteriorFiltrationStep D i) (L.pi_smul_mem_exteriorFiltration D i)) a x

private def coordinateReduction :
    letI := Module.compHom κ D.reduction; (Fin n → A) →ₗ[A] (Fin n → κ) := by
  letI := Module.compHom κ D.reduction
  exact { toFun := fun x k => D.reduction (x k)
          map_add' := by intros; ext k; simp
          map_smul' := by
            intro a x
            ext k
            change D.reduction (a * x k) = D.reduction a * D.reduction (x k)
            exact map_mul D.reduction a (x k) }

private def normReductionA (i : ℕ) :
    letI := Module.compHom κ D.reduction
    L.NormStepQuotient D i →ₗ[A] (Fin n → κ) := by
  letI := Module.compHom κ D.reduction
  let g := (coordinateReduction D).comp (L.normLattice π (i+1)).subtype
  refine (L.normLatticeStep D i).liftQ g ?_
  intro x hx
  obtain ⟨y, _, he⟩ := (L.mem_normLatticeStep D i x).mp hx
  change (fun k => D.reduction (x.val k)) = 0
  rw [← he]
  ext k
  simp [Pi.smul_apply, map_mul, D.reduction_uniformizer]

/-- The coordinate reduction, on the norm quotient. -/
def normStepReduction (i : ℕ) :
    letI := L.normStepModule D i
    L.NormStepQuotient D i →ₗ[κ] (Fin n → κ) := by
  letI := L.normStepModule D i
  letI := Module.compHom κ D.reduction
  refine { toFun := L.normReductionA D i
           map_add' := map_add (L.normReductionA D i)
           map_smul' := ?_ }
  intro a x
  obtain ⟨b, rfl⟩ := D.reduction_surjective a
  rw [L.normStep_scalar D i]
  exact map_smul (L.normReductionA D i) b x

theorem normStepReduction_mk (i : ℕ) (x : L.normLattice π (i+1)) :
    letI := L.normStepModule D i
    L.normStepReduction D i (Submodule.Quotient.mk x) =
      fun k => D.reduction (x.val k) := rfl

private theorem reduction_zero_iff (a : A) : D.reduction a = 0 ↔ π ∣ a := by
  change a ∈ RingHom.ker D.reduction ↔ _
  rw [D.reduction_kernel, Ideal.mem_span_singleton]

private theorem coordinateReduction_zero_iff (x : Fin n → A) :
    (fun k => D.reduction (x k)) = 0 ↔ x ∈ L.scalarLattice ⊤ π := by
  constructor
  · intro hx
    have hd : ∀ k, π ∣ x k := fun k =>
      (reduction_zero_iff D (x k)).mp (congrFun hx k)
    let y : Fin n → A := fun k => (hd k).choose
    apply (L.mem_scalarLattice ⊤ π x).mpr
    refine ⟨y, Submodule.mem_top, ?_⟩
    ext k
    exact (hd k).choose_spec.symm
  · intro hx
    obtain ⟨y, _, he⟩ := (L.mem_scalarLattice ⊤ π x).mp hx
    rw [← he]
    ext k
    simp [Pi.smul_apply, map_mul, D.reduction_uniformizer]

theorem normStepReduction_ker (i : ℕ) :
    letI := L.normStepModule D i
    LinearMap.ker (L.normStepReduction D i) = L.normStepKernel D i := by
  letI := L.normStepModule D i
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) z
  rw [LinearMap.mem_ker, L.normStepReduction_mk, L.mem_normStepKernel_mk]
  change (fun k => D.reduction (x.val k)) = 0 ↔
    x.val ∈ L.scalarLattice (L.pairingLattice π i) π
  exact (L.coordinateReduction_zero_iff D x).trans
    (L.pairingLattice_succ_mem_pi_iff D i x.property.1)

private def residueFunctional (f : (Fin n → A) →ₗ[A] A) : (Fin n → κ) →ₗ[κ] κ :=
  coordinateFunctional (fun k => D.reduction (f (Pi.single k 1)))

private theorem residueFunctional_integral (f : (Fin n → A) →ₗ[A] A) (x : Fin n → A) :
    residueFunctional D f (fun k => D.reduction (x k)) = D.reduction (f x) := by
  change (∑ k, D.reduction (f (Pi.single k 1)) * D.reduction (x k)) = D.reduction (f x)
  rw [← functional_coordinates f x, map_sum]
  simp only [map_mul]

private def normFunctional (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    letI := L.normStepModule D i; L.NormStepQuotient D i →ₗ[κ] κ := by
  letI := L.normStepModule D i
  exact (residueFunctional D f).comp (L.normStepReduction D i)

private theorem normFunctional_mk (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (a : L.normLattice π (i+1)) :
    letI := L.normStepModule D i
    L.normFunctional D i f (Submodule.Quotient.mk a) = D.reduction (f a) :=
  residueFunctional_integral D f a

/-- Contraction by the functional induced by the integral f. -/
def normStepContraction (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    letI := L.normStepModule D i
    (⋀[κ]^2 (L.NormStepQuotient D i)) →ₗ[κ] L.NormStepQuotient D i := by
  letI := L.normStepModule D i
  exact exteriorContraction (L.normFunctional D i f)

theorem normStepContraction_mk (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (a b : L.normLattice π (i+1)) :
    letI := L.normStepModule D i
    L.normStepContraction D i f (exteriorPower.ιMulti κ 2
      ![Submodule.Quotient.mk a, Submodule.Quotient.mk b]) =
      Submodule.Quotient.mk (f a • b - f b • a) := by
  letI := L.normStepModule D i
  change exteriorContraction (L.normFunctional D i f) _ = _
  rw [exteriorContraction_ιMulti, L.normFunctional_mk, L.normFunctional_mk,
    L.normStep_scalar, L.normStep_scalar]
  change f a • (L.normLatticeStep D i).mkQ b -
    f b • (L.normLatticeStep D i).mkQ a =
      (L.normLatticeStep D i).mkQ (f a • b - f b • a)
  rw [map_sub, map_smul, map_smul]

/-- Lift precisely the functionals that annihilate the reduction kernel. -/
theorem exists_functional_of_annihilates (i : ℕ) :
    letI := L.normStepModule D i
    ∀ (h : L.NormStepQuotient D i →ₗ[κ] κ)
      (hh : ∀ u ∈ L.normStepKernel D i, h u = 0),
      ∃ f : (Fin n → A) →ₗ[A] A,
        ∀ a : L.normLattice π (i+1), h (Submodule.Quotient.mk a) = D.reduction (f a) := by
  letI := L.normStepModule D i
  intro h hh
  let p := L.normStepReduction D i
  have hk : LinearMap.ker p ≤ LinearMap.ker h := by
    intro x hx
    exact hh x (by rwa [L.normStepReduction_ker D i] at hx)
  let q := (LinearMap.ker p).liftQ h hk
  let g := q.comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := g.exists_extend
  have hGp : ∀ x, G (p x) = h x := by
    intro x
    have hge := congrArg (fun e => e (p.quotKerEquivRange ((LinearMap.ker p).mkQ x))) hG
    change G (p x) = q (p.quotKerEquivRange.symm
      (p.quotKerEquivRange ((LinearMap.ker p).mkQ x))) at hge
    rw [LinearEquiv.symm_apply_apply] at hge
    exact hge
  let c : Fin n → A := fun k => (D.reduction_surjective (G (Pi.single k 1))).choose
  have hc : ∀ k, D.reduction (c k) = G (Pi.single k 1) := fun k =>
    (D.reduction_surjective (G (Pi.single k 1))).choose_spec
  refine ⟨coordinateFunctional c, ?_⟩
  intro a
  rw [← hGp, L.normStepReduction_mk]
  change G (fun k => D.reduction (a.val k)) = D.reduction (∑ k, c k * a.val k)
  rw [← functional_coordinates G, map_sum]
  simp only [map_mul, hc]

private def integralContractionValue (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (z : L.exteriorFiltration D i) : L.normLattice π i :=
  ⟨(L.exteriorContraction_exteriorFiltration_mem D i f z.property).choose,
    (L.exteriorContraction_exteriorFiltration_mem D i f z.property).choose_spec.1⟩

private theorem integralContractionValue_spec (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (z : L.exteriorFiltration D i) :
    integralVector (F := F) (L.integralContractionValue D i f z).val =
      φ π ^ i • exteriorContraction (extendedFunctional (F := F) f) z.val := by
  have he := (L.exteriorContraction_exteriorFiltration_mem D i f z.property).choose_spec.2
  have hs := congrArg (fun v : V => φ π ^ i • v) he
  rw [smul_smul, scale_cancel D i, one_smul] at hs
  exact hs.symm

private theorem integralContractionValue_unique (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (z : L.exteriorFiltration D i) (b : L.normLattice π i)
    (hb : integralVector (F := F) b.val =
      φ π ^ i • exteriorContraction (extendedFunctional (F := F) f) z.val) :
    L.integralContractionValue D i f z = b := by
  apply Subtype.ext
  apply integralVector_injective (F := F)
  exact (L.integralContractionValue_spec D i f z).trans hb.symm

private def integralContraction (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    (L.exteriorFiltration D i) →ₗ[A] L.normLattice π i where
  toFun := L.integralContractionValue D i f
  map_add' z w := by
    apply L.integralContractionValue_unique D i f (z+w)
    change integralVector (F := F)
      ((L.integralContractionValue D i f z).val +
        (L.integralContractionValue D i f w).val) = _
    rw [map_add, L.integralContractionValue_spec, L.integralContractionValue_spec]
    simp only [Submodule.coe_add, map_add, smul_add]
  map_smul' a z := by
    apply L.integralContractionValue_unique D i f (a • z)
    change integralVector (F := F) (a • (L.integralContractionValue D i f z).val) =
      φ π ^ i • exteriorContraction (extendedFunctional (F := F) f) (φ a • z.val)
    rw [integralVector_smul, L.integralContractionValue_spec, map_smul]
    exact smul_comm _ _ _

private theorem integralContraction_spec (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (z : L.exteriorFiltration D i) :
    integralVector (F := F) (L.integralContraction D i f z).val =
      φ π ^ i • exteriorContraction (extendedFunctional (F := F) f) z.val :=
  L.integralContractionValue_spec D i f z

private theorem scaledIntegralWedge_mem (i : ℕ)
    (a b : L.normLattice π (i+1)) :
    (φ π)⁻¹ ^ (i+1) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) a.val, integralVector (F := F) b.val] ∈
        L.exteriorFiltration D (i+1) := by
  apply L.latticeWedge_le_exteriorFiltration D le_rfl
  exact Submodule.subset_span (Set.mem_range_self (a,b))

private theorem integralContraction_pure (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (a b : L.normLattice π (i+1)) (z : L.exteriorFiltration D (i+1))
    (hz : z.val = (φ π)⁻¹ ^ (i+1) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) a.val, integralVector (F := F) b.val]) :
    L.integralContraction D (i+1) f z = f a • b - f b • a := by
  apply Subtype.ext
  apply integralVector_injective (F := F)
  have hs := L.integralContraction_spec D (i+1) f z
  rw [hz, map_smul, exteriorContraction_ιMulti,
    extendedFunctional_integral, extendedFunctional_integral,
    smul_smul, scale_cancel D (i+1), one_smul] at hs
  exact hs.trans (by
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, integralVector_smul])

private theorem integralContraction_previous (i : ℕ) (f : (Fin n → A) →ₗ[A] A)
    (z : L.exteriorFiltration D (i+1)) (hz : z ∈ L.exteriorFiltrationStep D i) :
    L.integralContraction D (i+1) f z ∈ L.normLatticeStep D i := by
  let w : L.exteriorFiltration D i := ⟨z.val, hz⟩
  let b := L.integralContraction D i f w
  apply (L.mem_normLatticeStep D i _).mpr
  refine ⟨b.val, b.property, ?_⟩
  apply integralVector_injective (F := F)
  calc
    integralVector (F := F) (π • b.val) = φ π • integralVector (F := F) b.val :=
      integralVector_smul π b.val
    _ = φ π • (φ π ^ i • exteriorContraction (extendedFunctional (F := F) f) z.val) :=
      congrArg (fun v : V => φ π • v) (L.integralContraction_spec D i f w)
    _ = φ π ^ (i+1) • exteriorContraction (extendedFunctional (F := F) f) z.val := by
      rw [smul_smul, pow_succ']
    _ = integralVector (F := F) (L.integralContraction D (i+1) f z).val :=
      (L.integralContraction_spec D (i+1) f z).symm

private def stepContractionFactorA (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    L.ExteriorStepQuotient D i →ₗ[A] L.NormStepQuotient D i :=
  (L.exteriorFiltrationStep D i).liftQ
    ((L.normLatticeStep D i).mkQ.comp (L.integralContraction D (i+1) f))
    (by
      intro z hz
      exact (Submodule.Quotient.mk_eq_zero (L.normLatticeStep D i)).mpr
        (L.integralContraction_previous D i f z hz))

private def stepContractionFactor (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    L.ExteriorStepQuotient D i →ₗ[κ] L.NormStepQuotient D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  refine { toFun := L.stepContractionFactorA D i f
           map_add' := map_add (L.stepContractionFactorA D i f)
           map_smul' := ?_ }
  intro a z
  obtain ⟨b, rfl⟩ := D.reduction_surjective a
  rw [L.exteriorStep_scalar, map_smul, RingHom.id_apply, L.normStep_scalar]

private theorem stepContractionFactor_comp (i : ℕ) (f : (Fin n → A) →ₗ[A] A) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    (L.stepContractionFactor D i f).comp (L.exteriorStepMap D i) =
      L.normStepContraction D i f := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  apply exteriorPower.linearMap_ext
  ext v
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) (v 0)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) (v 1)
  have hv : v = ![Submodule.Quotient.mk a, Submodule.Quotient.mk b] := by
    ext k
    fin_cases k
    · exact ha.symm
    · exact hb.symm
  change L.stepContractionFactor D i f (L.exteriorStepMap D i
    (exteriorPower.ιMulti κ 2 v)) =
      L.normStepContraction D i f (exteriorPower.ιMulti κ 2 v)
  rw [hv, L.exteriorStepMap_mk, L.normStepContraction_mk]
  change Submodule.Quotient.mk (L.integralContraction D (i+1) f
    ⟨(φ π)⁻¹ ^ (i+1) • exteriorPower.ιMulti F 2
      ![integralVector (F := F) a.val, integralVector (F := F) b.val], _⟩) = _
  apply congrArg (fun x : L.normLattice π (i+1) => (L.normLatticeStep D i).mkQ x)
  exact L.integralContraction_pure D i f a b _ rfl

/-- The author's component comparison, descended through the J quotient. -/
theorem normStepContraction_eq_zero_of_exteriorStepMap_eq_zero (i : ℕ)
    (f : (Fin n → A) →ₗ[A] A) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    ∀ {z : ⋀[κ]^2 (L.NormStepQuotient D i)}, L.exteriorStepMap D i z = 0 →
      L.normStepContraction D i f z = 0 := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  intro z hz
  have h := congrArg (fun g => g z) (L.stepContractionFactor_comp D i f)
  change L.stepContractionFactor D i f (L.exteriorStepMap D i z) =
    L.normStepContraction D i f z at h
  rw [hz, map_zero] at h
  exact h.symm

section DualContractions
variable {M : Type*} [AddCommGroup M] [Module κ M]

private def dualEvaluation (z : ⋀[κ]^2 M) : Module.Dual κ (⋀[κ]^2 M) →ₗ[κ] κ where
  toFun h := h z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualPairAlternating (z : ⋀[κ]^2 M) :
    (Module.Dual κ M) [⋀^Fin 2]→ₗ[κ] κ :=
  (dualEvaluation z).compAlternatingMap (exteriorPower.alternatingMapToDual κ M 2)

private theorem dualPairing_contraction (h g : Module.Dual κ M) (z : ⋀[κ]^2 M) :
    exteriorPower.pairingDual κ M 2 (exteriorPower.ιMulti κ 2 ![h,g]) z =
      g (exteriorContraction h z) := by
  have he : exteriorPower.pairingDual κ M 2 (exteriorPower.ιMulti κ 2 ![h,g]) =
      g.comp (exteriorContraction h) := by
    apply exteriorPower.linearMap_ext
    ext v
    have hv : v = ![v 0,v 1] := by ext k; fin_cases k <;> rfl
    change exteriorPower.pairingDual κ M 2 (exteriorPower.ιMulti κ 2 ![h,g])
      (exteriorPower.ιMulti κ 2 v) = g (exteriorContraction h (exteriorPower.ιMulti κ 2 v))
    rw [hv, exteriorPower.pairingDual_ιMulti_ιMulti, exteriorContraction_ιMulti]
    simp [Matrix.det_fin_two, smul_eq_mul, mul_comm]
  exact congrArg (fun f => f z) he

private theorem dualPairAlternating_contraction (h g : Module.Dual κ M) (z : ⋀[κ]^2 M) :
    dualPairAlternating z ![h,g] = g (exteriorContraction h z) := by
  change ((exteriorPower.alternatingMapToDual κ M 2) ![h,g]) z = _
  have he := dualPairing_contraction h g z
  simpa only [exteriorPower.pairingDual,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using he

/-- Finite dual pairing detects the exterior element under the contracted condition. -/
private theorem exteriorPower_two_eq_zero_of_contraction_eq_zero [Module.Finite κ M]
    (u : M) {z : ⋀[κ]^2 M}
    (hz : ∀ h : M →ₗ[κ] κ, h u = 0 → exteriorContraction h z = 0) :
    z = 0 := by
  let P := dualPairAlternating z
  have hp : ∀ h : Module.Dual κ M, h u = 0 → ∀ g, P ![h,g] = 0 := by
    intro h hh g
    rw [dualPairAlternating_contraction, hz h hh, map_zero]
  have hpairs : ∀ h g : Module.Dual κ M, P ![h,g] = 0 := by
    intro h g
    by_cases hh : h u = 0
    · exact hp h hh g
    · let c : κ := g u / h u
      let g' : Module.Dual κ M := g - c • h
      have hg' : g' u = 0 := by
        change g u - c * h u = 0
        dsimp [c]
        rw [div_mul_cancel₀ _ hh, sub_self]
      have hself : P ![h,h] = 0 :=
        P.map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
      have hl : P ![g',h] = P ![g,h] - c * P ![h,h] := by
        change P.curryLeft (g-c • h) ![h] = _
        simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
          AlternatingMap.curryLeft_apply_apply, smul_eq_mul]
      rw [hself, mul_zero, sub_zero] at hl
      have hgh : P ![g,h] = 0 := hl.symm.trans (hp g' hg' h)
      have hs := P.map_swap ![g,h] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      have hswap : (![g,h] : Fin 2 → Module.Dual κ M) ∘
          Equiv.swap (0 : Fin 2) 1 = ![h,g] := by
        ext k
        fin_cases k <;> simp
      rw [hswap, hgh, neg_zero] at hs
      exact hs
  have heval : (dualEvaluation z).comp (exteriorPower.pairingDual κ M 2) = 0 := by
    apply exteriorPower.linearMap_ext
    ext v
    have hv : v = ![v 0,v 1] := by ext k; fin_cases k <;> rfl
    change exteriorPower.pairingDual κ M 2 (exteriorPower.ιMulti κ 2 v) z = 0
    rw [hv, exteriorPower.pairingDual, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact hpairs (v 0) (v 1)
  have hz0 : z = 0 := by
    by_contra hne
    have hnot : z ∉ (⊥ : Submodule κ (⋀[κ]^2 M)) := by simpa using hne
    obtain ⟨h, hh, _⟩ := Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨p, hp⟩ := (exteriorPower.bijective_pairingDual
      (R := κ) (M := M) (n := 2)).2 h
    apply hh
    rw [← hp]
    exact congrArg (fun f => f p) heval
  exact hz0

theorem exteriorPower_two_eq_wedge_of_contraction_eq_zero [Module.Finite κ M]
    (u : M) {z : ⋀[κ]^2 M}
    (hz : ∀ h : M →ₗ[κ] κ, h u = 0 → exteriorContraction h z = 0) :
    ∃ v : M, z = exteriorPower.ιMulti κ 2 ![u,v] := by
  refine ⟨0, ?_⟩
  rw [exteriorPower_two_eq_zero_of_contraction_eq_zero u hz]
  exact ((exteriorPower.ιMulti κ 2).map_coord_zero (1 : Fin 2) rfl).symm

end DualContractions

private theorem normStep_finite (i : ℕ) :
    letI := L.normStepModule D i; Module.Finite κ (L.NormStepQuotient D i) :=
  ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction π D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))

private theorem unit_of_reduction_ne_zero (a : A) (ha : D.reduction a ≠ 0) : IsUnit a := by
  have ha0 : a ≠ 0 := by intro h; exact ha (by simp [h])
  obtain ⟨m, v, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ha0 D.uniformizer_irreducible
  cases m with
  | zero =>
    have he' : a = (v : A) := by simpa only [pow_zero, mul_one] using he
    rw [he']
    exact v.isUnit
  | succ m =>
    have hz : D.reduction a = 0 := by
      rw [he, map_mul, map_pow, D.reduction_uniformizer, zero_pow (by omega), mul_zero]
    exact (ha hz).elim

/-- Injectivity of the same source scaled-wedge step map. -/
theorem exteriorStepMap_injective (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    Function.Injective (L.exteriorStepMap D i) := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  letI := L.normStep_finite D i
  have hzero : ∀ z : ⋀[κ]^2 (L.NormStepQuotient D i),
      L.exteriorStepMap D i z = 0 → z = 0 := by
    intro z hz
    obtain ⟨u, hu⟩ := (finrank_le_one_iff).mp (L.normStepKernel_finrank_le_one D i)
    have hcontract : ∀ h : L.NormStepQuotient D i →ₗ[κ] κ,
        h u.val = 0 → exteriorContraction h z = 0 := by
      intro h hhu
      have hD : ∀ w ∈ L.normStepKernel D i, h w = 0 := by
        intro w hw
        obtain ⟨c, hc⟩ := hu ⟨w,hw⟩
        have he : c • u.val = w := congrArg Subtype.val hc
        rw [← he, map_smul, hhu, smul_zero]
      obtain ⟨f, hf⟩ := L.exists_functional_of_annihilates D i h hD
      have he : L.normFunctional D i f = h := by
        apply LinearMap.ext
        intro w
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (L.normLatticeStep D i) w
        exact (L.normFunctional_mk D i f a).trans (hf a).symm
      have hc := L.normStepContraction_eq_zero_of_exteriorStepMap_eq_zero D i f hz
      have hec := congrArg (fun q : L.NormStepQuotient D i →ₗ[κ] κ =>
        exteriorContraction q z) he
      exact hec.symm.trans hc
    exact exteriorPower_two_eq_zero_of_contraction_eq_zero u.val hcontract
  intro z w h
  exact sub_eq_zero.mp (hzero (z-w) (by rw [map_sub, h, sub_self]))

/-- The map in `eq:N-exterior-quotient` is a linear equivalence. -/
def exteriorStepEquiv (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    (⋀[κ]^2 (L.NormStepQuotient D i)) ≃ₗ[κ] L.ExteriorStepQuotient D i := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  exact LinearEquiv.ofBijective (L.exteriorStepMap D i)
    ⟨L.exteriorStepMap_injective D i, L.exteriorStepMap_surjective D i⟩

/-- The equivalence on filtration steps acts by the exterior quotient map. -/
theorem exteriorStepEquiv_apply (i : ℕ) :
    letI := L.normStepModule D i; letI := L.exteriorStepModule D i
    ∀ z, L.exteriorStepEquiv D i z = L.exteriorStepMap D i z := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  intro z
  rfl

end LocalDensityMass.BasedLattice
