import LocalDensityMass.Geometry.Kernel.SchemeKernel.DilatationKernel

/-! Finite divided equation families, retaining exact saturation. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineDilatation
variable (A : Type*) [CommRing A] [IsDomain A]
variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
variable (π : A) {σ : Type*} (g : σ → R) (q : R →ₐ[A] B)
local notation "S" => Ring A F R π g
local instance finiteAmbientCommRing : CommRing S := Ideal.Quotient.commRing _
local instance finiteAmbientSMul : SMul S S := ⟨(· * ·)⟩
local instance finiteAmbientDistrib : DistribMulAction S S :=
  (Semiring.toModule : Module S S).toDistribMulAction
local instance finiteAmbientModule : Module S S := Semiring.toModule

omit [IsDomain A] [IsFractionRing A F] in
/-- An old generating family computes a literal scalar factor for its extended
coefficient ideal; no cancellation or domain premise on the ambient is used. -/
theorem coefficientKernel_le_scaled_span {ι : Type*} (x : ι → R) (y : ι → S)
    (hx : Ideal.span (Set.range x) = RingHom.ker q.toRingHom)
    (hy : ∀ i, comparison A F R π g (x i) = algebraMap A S π ^ 2 * y i) :
    coefficientKernel A F R B π g q ≤
      Ideal.span ({algebraMap A S π ^ 2} : Set S) * Ideal.span (Set.range y) := by
  rw [coefficientKernel, ← hx]
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change comparison A F R π g (x i) ∈
    Ideal.span ({algebraMap A S π ^ 2} : Set S) * Ideal.span (Set.range y)
  rw [hy]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span ⟨i, rfl⟩)

omit [IsDomain A] [IsFractionRing A F] in
/-- The old coefficient ideal is precisely pi-squared times the chosen divided
relation ideal; this is a ring-ideal equality, not differential cancellation. -/
theorem coefficientKernel_eq_scaled_span {ι : Type*} (x : ι → R) (y : ι → S)
    (hx : Ideal.span (Set.range x) = RingHom.ker q.toRingHom)
    (hy : ∀ i, comparison A F R π g (x i) = algebraMap A S π ^ 2 * y i) :
    coefficientKernel A F R B π g q =
      Ideal.span ({algebraMap A S π ^ 2} : Set S) * Ideal.span (Set.range y) := by
  apply le_antisymm (coefficientKernel_le_scaled_span A F R B π g q x y hx hy)
  rw [Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨r, hr, z, ⟨i, rfl⟩, rfl⟩
  have hre : r = algebraMap A S π ^ 2 := Set.mem_singleton_iff.mp hr
  rw [hre]
  change algebraMap A S π ^ 2 * y i ∈ coefficientKernel A F R B π g q
  rw [← hy]
  apply Ideal.mem_map_of_mem
  rw [← hx]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A generating family for the old kernel gives the entire divided-equation
ideal. Cancellation uses the saturated ambient ring only. -/
theorem dividedKernelIdeal_eq_span (hπ : π ≠ 0) {ι : Type*}
    (x : ι → R) (y : ι → S)
    (hx : Ideal.span (Set.range x) = RingHom.ker q.toRingHom)
    (hy : ∀ i, comparison A F R π g (x i) = algebraMap A S π ^ 2 * y i) :
    dividedKernelIdeal A F R B π g q = Ideal.span (Set.range y) := by
  have hi := coefficientKernel_le_scaled_span A F R B π g q x y hx hy
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨u, hu, he⟩
    have hcu : comparison A F R π g u ∈ coefficientKernel A F R B π g q :=
      Ideal.mem_map_of_mem _ hu
    obtain ⟨v, hv, hve⟩ := Ideal.mem_span_singleton_mul.mp (hi hcu)
    have hvz : v = z := by
      apply smul_right_injective S (pow_ne_zero 2 hπ)
      simpa only [Algebra.smul_def, map_pow] using hve.trans he
    exact hvz ▸ hv
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    have hxi : q (x i) = 0 := by
      change x i ∈ RingHom.ker q.toRingHom
      rw [← hx]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact ⟨x i, hxi, hy i⟩

/-- The complete new kernel is the uniformizer-power saturation of this
specific divided family, with no already-saturated-ideal premise. -/
theorem map_kernel_iff_family [IsDiscreteValuationRing A] (hπ : Irreducible π)
    (hq : Function.Surjective q) {ι : Type*} (x : ι → R) (y : ι → S)
    (hx : Ideal.span (Set.range x) = RingHom.ker q.toRingHom)
    (hy : ∀ i, comparison A F R π g (x i) = algebraMap A S π ^ 2 * y i)
    (z : S) : map A F R B π g q z = 0 ↔
      ∃ t : ℕ, π ^ t • z ∈ Ideal.span (Set.range y) := by
  have hd : ∀ u : R, q u = 0 → ∃ v : S,
      comparison A F R π g u = algebraMap A S π ^ 2 * v := by
    intro u hu
    have hi := coefficientKernel_le_scaled_span A F R B π g q x y hx hy
    obtain ⟨v, _, he⟩ := Ideal.mem_span_singleton_mul.mp
      (hi (Ideal.mem_map_of_mem (comparison A F R π g).toRingHom hu))
    exact ⟨v, he.symm⟩
  rw [map_kernel_iff_divided_power A F R B π g q hπ hq hd,
    dividedKernelIdeal_eq_span A F R B π g q hπ.ne_zero x y hx hy]

end LocalDensityMass.AffineDilatation

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
@[reducible] def finiteQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def finiteChartCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing

/-- Noetherianity of the same smooth chart derives finite old kernel generators. -/
theorem exists_old_kernel_generators : ∃ t : ℕ, ∃ x : Fin t → Ambient G a c,
    Ideal.span (Set.range x) = RingHom.ker (comparison G a c).toRingHom := by
  letI : Algebra.Smooth A (Ambient G a c) := ambient_smooth G a c
  letI : IsNoetherianRing (Ambient G a c) := Algebra.FiniteType.isNoetherianRing A _
  exact Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (RingHom.ker (comparison G a c).toRingHom))

def oldKernelGeneratorCount : ℕ := (exists_old_kernel_generators G a c).choose

def oldKernelGenerators : Fin (oldKernelGeneratorCount G a c) → Ambient G a c :=
  (exists_old_kernel_generators G a c).choose_spec.choose

theorem oldKernelGenerators_span : Ideal.span (Set.range (oldKernelGenerators G a c)) =
    RingHom.ker (comparison G a c).toRingHom :=
  (exists_old_kernel_generators G a c).choose_spec.choose_spec

theorem oldKernelGenerators_mem (i : Fin (oldKernelGeneratorCount G a c)) :
    comparison G a c (oldKernelGenerators G a c i) = 0 := by
  change oldKernelGenerators G a c i ∈ RingHom.ker (comparison G a c).toRingHom
  rw [← oldKernelGenerators_span]
  exact Ideal.subset_span ⟨i, rfl⟩

variable [IsDomain A] [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def finiteClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def finiteClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def finiteClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def finiteClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance finiteClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (π : A)
variable [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Algebra.FiniteType A B] [Fintype k]
variable (hπ : Irreducible π)
  (hk : RingHom.ker (algebraMap A k) = IsLocalRing.maximalIdeal A)
  (hks : Function.Surjective (algebraMap A k))
  (hr : s + Module.finrank k (k ⊗[A] identityDifferential (A := A) B) = N)

/-- The unique divisions supply the finite new equations. -/
def dividedKernelGenerators (i : Fin (oldKernelGeneratorCount G a c)) : DividedAmbient G a c k F π :=
  (kernel_divided_equation G a c k F π hπ hk hks hr
    (oldKernelGenerators G a c i) (oldKernelGenerators_mem G a c i)).exists.choose

/-- Both coefficient law and new kernel membership are derived. -/
theorem dividedKernelGenerators_spec (i : Fin (oldKernelGeneratorCount G a c)) :
    AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k)
      (oldKernelGenerators G a c i) =
      algebraMap A (DividedAmbient G a c k F π) π ^ 2 *
        dividedKernelGenerators G a c k F π hπ hk hks hr i ∧
    dividedComparison G a c k F π (dividedKernelGenerators G a c k F π hπ hk hks hr i) = 0 :=
  (kernel_divided_equation G a c k F π hπ hk hks hr
    (oldKernelGenerators G a c i) (oldKernelGenerators_mem G a c i)).exists.choose_spec

/-- This finite family generates ALL divided old equations, before saturation. -/
theorem dividedKernelGenerators_span :
    dividedEquationsIdeal G a c k F π =
      Ideal.span (Set.range (dividedKernelGenerators G a c k F π hπ hk hks hr)) :=
  AffineDilatation.dividedKernelIdeal_eq_span A F (Ambient G a c) (Initial G a c) π
    (centerGenerators G a c k) (comparison G a c) hπ.ne_zero (oldKernelGenerators G a c)
    (dividedKernelGenerators G a c k F π hπ hk hks hr) (oldKernelGenerators_span G a c)
    (fun i => (dividedKernelGenerators_spec G a c k F π hπ hk hks hr i).1)

/-- The finite relation ideal retains the exact pi-squared coefficient factor. -/
theorem coefficientKernel_eq_finite_span :
    AffineDilatation.coefficientKernel A F (Ambient G a c) (Initial G a c) π
      (centerGenerators G a c k) (comparison G a c) =
      Ideal.span ({algebraMap A (DividedAmbient G a c k F π) π ^ 2} :
        Set (DividedAmbient G a c k F π)) *
      Ideal.span (Set.range (dividedKernelGenerators G a c k F π hπ hk hks hr)) :=
  AffineDilatation.coefficientKernel_eq_scaled_span A F (Ambient G a c) (Initial G a c) π
    (centerGenerators G a c k) (comparison G a c) (oldKernelGenerators G a c)
    (dividedKernelGenerators G a c k F π hπ hk hks hr) (oldKernelGenerators_span G a c)
    (fun i => (dividedKernelGenerators_spec G a c k F π hπ hk hks hr i).1)

/-- The entire divided kernel is the pi-power saturation of the chosen
finite family. This does not assert that its ideal is already saturated. -/
theorem dividedComparison_finiteKernel_iff (z : DividedAmbient G a c k F π) :
    dividedComparison G a c k F π z = 0 ↔ ∃ t : ℕ,
      π ^ t • z ∈ Ideal.span (Set.range (dividedKernelGenerators G a c k F π hπ hk hks hr)) := by
  rw [dividedComparison_kernel_iff G a c k F π hπ hk hks hr,
    dividedKernelGenerators_span G a c k F π hπ hk hks hr]

/-- Same finite relation ideal computes the successor-open kernel. -/
theorem dividedSuccessorComparison_finiteKernel_iff (z : DividedAmbient G a c k F π) :
    dividedSuccessorComparison G a c k F π hπ.ne_zero z = 0 ↔ ∃ t : ℕ,
      π ^ t • z ∈ Ideal.span (Set.range (dividedKernelGenerators G a c k F π hπ hk hks hr)) := by
  rw [dividedSuccessorComparison_kernel]
  exact dividedComparison_finiteKernel_iff G a c k F π hπ hk hks hr z

/-- A-linear differentiation preserves the literal pi-squared factor for every
selected finite equation, without cancellation in differentials. -/
theorem dividedKernelGenerators_differential (i : Fin (oldKernelGeneratorCount G a c)) :
    KaehlerDifferential.D A (DividedAmbient G a c k F π)
      (AffineDilatation.comparison A F (Ambient G a c) π (centerGenerators G a c k)
        (oldKernelGenerators G a c i)) = π ^ 2 •
      KaehlerDifferential.D A (DividedAmbient G a c k F π)
        (dividedKernelGenerators G a c k F π hπ hk hks hr i) := by
  rw [(dividedKernelGenerators_spec G a c k F π hπ hk hks hr i).1,
    ← map_pow, ← Algebra.smul_def]
  exact (KaehlerDifferential.D A (DividedAmbient G a c k F π)).map_smul _ _

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage constructs a finite old/divided equation family,
its differential laws and both complete saturated finite kernel descriptions. -/
theorem geometricDilatationStage_finiteDividedKernel
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))) ∧
      ∃ (t : ℕ) (x : Fin t → Ambient G a c)
        (y : Fin t → Center.DividedAmbient G a c κ F D.uniformizer),
        Ideal.span (Set.range x) = RingHom.ker (comparison G a c).toRingHom ∧
        (∀ i, comparison G a c (x i) = 0 ∧
          AffineDilatation.comparison A F (Ambient G a c) D.uniformizer
            (Center.centerGenerators G a c κ) (x i) =
            algebraMap A (Center.DividedAmbient G a c κ F D.uniformizer) D.uniformizer ^ 2 * y i ∧
          Center.dividedComparison G a c κ F D.uniformizer (y i) = 0 ∧
          KaehlerDifferential.D A (Center.DividedAmbient G a c κ F D.uniformizer)
            (AffineDilatation.comparison A F (Ambient G a c) D.uniformizer
              (Center.centerGenerators G a c κ) (x i)) = D.uniformizer ^ 2 •
            KaehlerDifferential.D A (Center.DividedAmbient G a c κ F D.uniformizer) (y i)) ∧
        Center.dividedEquationsIdeal G a c κ F D.uniformizer = Ideal.span (Set.range y) ∧
        AffineDilatation.coefficientKernel A F (Ambient G a c) (Initial G a c) D.uniformizer
          (Center.centerGenerators G a c κ) (comparison G a c) =
          Ideal.span ({algebraMap A (Center.DividedAmbient G a c κ F D.uniformizer) D.uniformizer ^ 2} : Set (Center.DividedAmbient G a c κ F D.uniformizer)) *
          Ideal.span (Set.range y) ∧
        (∀ z : Center.DividedAmbient G a c κ F D.uniformizer,
          (Center.dividedComparison G a c κ F D.uniformizer z = 0 ↔
            ∃ v : ℕ, D.uniformizer ^ v • z ∈ Ideal.span (Set.range y)) ∧
          (Center.dividedSuccessorComparison G a c κ F D.uniformizer
            D.uniformizer_irreducible.ne_zero z = 0 ↔
            ∃ v : ℕ, D.uniformizer ^ v • z ∈ Ideal.span (Set.range y))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hk : RingHom.ker (algebraMap A κ) = IsLocalRing.maximalIdeal A :=
    D.reduction_kernel.trans D.uniformizer_irreducible.maximalIdeal_eq.symm
  exact ⟨r, a, c, hu, Center.oldKernelGeneratorCount G a c,
    Center.oldKernelGenerators G a c,
    Center.dividedKernelGenerators G a c κ F D.uniformizer
      D.uniformizer_irreducible hk D.reduction_surjective hr,
    Center.oldKernelGenerators_span G a c,
    fun i => ⟨Center.oldKernelGenerators_mem G a c i,
      (Center.dividedKernelGenerators_spec G a c κ F D.uniformizer
        D.uniformizer_irreducible hk D.reduction_surjective hr i).1,
      (Center.dividedKernelGenerators_spec G a c κ F D.uniformizer
        D.uniformizer_irreducible hk D.reduction_surjective hr i).2,
      Center.dividedKernelGenerators_differential G a c κ F D.uniformizer
        D.uniformizer_irreducible hk D.reduction_surjective hr i⟩,
    Center.dividedKernelGenerators_span G a c κ F D.uniformizer
      D.uniformizer_irreducible hk D.reduction_surjective hr,
    Center.coefficientKernel_eq_finite_span G a c κ F D.uniformizer
      D.uniformizer_irreducible hk D.reduction_surjective hr,
    fun z => ⟨Center.dividedComparison_finiteKernel_iff G a c κ F D.uniformizer
      D.uniformizer_irreducible hk D.reduction_surjective hr z,
      Center.dividedSuccessorComparison_finiteKernel_iff G a c κ F D.uniformizer
        D.uniformizer_irreducible hk D.reduction_surjective hr z⟩⟩

end LocalDensityMass.BasedLattice
