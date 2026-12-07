import LocalDensityMass.Geometry.Smoothening.DilatationIdentityRange

/-! Exact length accounting for the same identity comparisons. Restricting an
linear map to torsion gives a kernel/image/cokernel balance. This reduces
strict defect decrease to a concrete inequality. It does not prove permissibility. -/
noncomputable section
open scoped nonZeroDivisors
namespace LocalDensityMass
namespace TorsionComparison
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N]

/-- The restriction of a linear map to the torsion submodules. -/
def map (f : M →ₗ[A] N) : Submodule.torsion A M →ₗ[A] Submodule.torsion A N where
  toFun x := ⟨f x, by
    obtain ⟨a, ha⟩ := x.property
    change (a : A) • (x : M) = 0 at ha
    refine ⟨a, ?_⟩
    change (a : A) • f (x : M) = 0
    rw [← f.map_smul, ha, map_zero]⟩
  map_add' _ _ := Subtype.ext (f.map_add _ _)
  map_smul' _ _ := Subtype.ext (f.map_smul _ _)

@[simp] theorem map_coe (f : M →ₗ[A] N) (x : Submodule.torsion A M) :
    (map f x : N) = f x := rfl

@[simp] theorem map_id : map (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by
  ext x
  rfl

/-- Restriction retains composition of the maps. -/
theorem map_comp {P : Type*} [AddCommGroup P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x
  rfl

/-- Its kernel records precisely the torsion elements killed by the given map. -/
theorem mem_ker (f : M →ₗ[A] N) (x : Submodule.torsion A M) :
    x ∈ LinearMap.ker (map f) ↔ f (x : M) = 0 := by
  rw [LinearMap.mem_ker]
  exact Subtype.ext_iff

/-- Image membership requires a torsion preimage, not merely an ambient preimage. -/
theorem mem_range (f : M →ₗ[A] N) (y : Submodule.torsion A N) :
    y ∈ LinearMap.range (map f) ↔ ∃ x : M, x ∈ Submodule.torsion A M ∧ f x = y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Exact additive accounting, retaining both kernel and torsion cokernel terms. -/
theorem length_balance (f : M →ₗ[A] N) :
    Module.length A (Submodule.torsion A N) + Module.length A (LinearMap.ker (map f)) =
      Module.length A (Submodule.torsion A M) +
        Module.length A (Submodule.torsion A N ⧸ LinearMap.range (map f)) := by
  have hM := Module.length_eq_add_of_exact (LinearMap.ker (map f)).subtype
    (LinearMap.ker (map f)).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have he := (map f).quotKerEquivRange.length_eq
  have hN := Module.length_eq_add_of_exact (LinearMap.range (map f)).subtype
    (LinearMap.range (map f)).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [he] at hM
  rw [hM, hN]
  exact (add_comm _ _).trans (add_assoc _ _ _).symm

end TorsionComparison

namespace TorsionComparison
universe u
variable {A κ M N : Type u} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
  [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
  [Module.Finite A M] [Module.Finite A N]
variable (D : DyadicBase A κ) (f : M →ₗ[A] N)
include D

omit [Module.Finite A N] in
/-- Kernel finiteness is derived from the finite torsion module. -/
theorem kernel_finite : Finite (LinearMap.ker (map f)) := by
  letI := torsion_finite (M := M) D
  exact Finite.of_injective Subtype.val Subtype.val_injective

omit [Module.Finite A M] in
/-- The torsion cokernel is a quotient of the finite target torsion module. -/
theorem cokernel_finite : Finite (Submodule.torsion A N ⧸ LinearMap.range (map f)) := by
  letI := torsion_finite (M := N) D
  exact Finite.of_surjective _ (Submodule.mkQ_surjective _)

omit [Module.Finite A N] in
theorem kernel_length_ne_top : Module.length A (LinearMap.ker (map f)) ≠ ⊤ := by
  letI := kernel_finite D f
  letI : IsArtinian A (LinearMap.ker (map f)) := isArtinian_of_finite
  exact Module.length_ne_top

omit [Module.Finite A M] in
theorem cokernel_length_ne_top :
    Module.length A (Submodule.torsion A N ⧸ LinearMap.range (map f)) ≠ ⊤ := by
  letI := cokernel_finite D f
  letI : IsArtinian A (Submodule.torsion A N ⧸ LinearMap.range (map f)) := isArtinian_of_finite
  exact Module.length_ne_top

omit D in
/-- Natural lengths are only used after the finite-length proofs. -/
def kernelLength (_D : DyadicBase A κ) (f : M →ₗ[A] N) : ℕ := (Module.length A (LinearMap.ker (map f))).toNat

omit D in
def cokernelLength (_D : DyadicBase A κ) (f : M →ₗ[A] N) : ℕ :=
  (Module.length A (Submodule.torsion A N ⧸ LinearMap.range (map f))).toNat

omit [Module.Finite A N] in
theorem kernelLength_coe : (kernelLength D f : ℕ∞) = Module.length A (LinearMap.ker (map f)) :=
  ENat.coe_toNat (kernel_length_ne_top D f)

omit [Module.Finite A M] in
theorem cokernelLength_coe : (cokernelLength D f : ℕ∞) =
    Module.length A (Submodule.torsion A N ⧸ LinearMap.range (map f)) :=
  ENat.coe_toNat (cokernel_length_ne_top D f)

end TorsionComparison
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- Length of the finite comparison kernel on identity torsion. -/
def geometricDilatationStage_identityTorsionKernelLength : ℕ :=
  TorsionComparison.kernelLength D (L.geometricDilatationStage_identityDifferentialMap D m)

/-- Length of the torsion cokernel, requiring torsion preimages. -/
def geometricDilatationStage_identityTorsionCokernelLength : ℕ :=
  TorsionComparison.cokernelLength D (L.geometricDilatationStage_identityDifferentialMap D m)

/-- The exact finite-comparison defect balance on the same stage counits. -/
theorem geometricDilatationStage_identityDefect_balance :
    L.geometricDilatationStage_identityDefect D m +
      L.geometricDilatationStage_identityTorsionKernelLength D m =
    L.geometricDilatationStage_identityDefect D 0 +
      L.geometricDilatationStage_identityTorsionCokernelLength D m := by
  have h := TorsionComparison.length_balance (L.geometricDilatationStage_identityDifferentialMap D m)
  rw [← L.geometricDilatationStage_identityDefect_coe D m,
    ← L.geometricDilatationStage_identityDefect_coe D 0,
    ← TorsionComparison.kernelLength_coe D _,
    ← TorsionComparison.cokernelLength_coe D _] at h
  exact_mod_cast h

/-- Strict decrease is exactly the missing kernel-versus-torsion-cokernel inequality. -/
theorem geometricDilatationStage_identityDefect_lt_iff :
    L.geometricDilatationStage_identityDefect D m <
      L.geometricDilatationStage_identityDefect D 0 ↔
    L.geometricDilatationStage_identityTorsionCokernelLength D m <
      L.geometricDilatationStage_identityTorsionKernelLength D m := by
  have h := L.geometricDilatationStage_identityDefect_balance D m
  omega

/-- Nonincrease is equivalently the non-strict torsion kernel/cokernel inequality. -/
theorem geometricDilatationStage_identityDefect_le_iff :
    L.geometricDilatationStage_identityDefect D m ≤
      L.geometricDilatationStage_identityDefect D 0 ↔
    L.geometricDilatationStage_identityTorsionCokernelLength D m ≤
      L.geometricDilatationStage_identityTorsionKernelLength D m := by
  have h := L.geometricDilatationStage_identityDefect_balance D m
  omega

end LocalDensityMass.BasedLattice

namespace LocalDensityMass.AffineEtaleReduction.Chain
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A) (D : DyadicBase A κ)

/-- Exact natural length balance for the internally constructed saturated successor. -/
theorem step_identityDefect_balance :
    (step F k K hk π hker hπ G).identityDefect D +
      TorsionComparison.kernelLength D (stepDifferentialMap F k K hk π hker hπ G) =
    G.identityDefect D +
      TorsionComparison.cokernelLength D (stepDifferentialMap F k K hk π hker hπ G) := by
  have h := TorsionComparison.length_balance (stepDifferentialMap F k K hk π hker hπ G)
  rw [← GroupAlgebra.identityDefect_coe (step F k K hk π hker hπ G) D,
    ← GroupAlgebra.identityDefect_coe G D,
    ← TorsionComparison.kernelLength_coe D _,
    ← TorsionComparison.cokernelLength_coe D _] at h
  exact_mod_cast h

/-- Permissibility must imply this precise inequality on the torsion map. -/
theorem step_identityDefect_lt_iff :
    (step F k K hk π hker hπ G).identityDefect D < G.identityDefect D ↔
    TorsionComparison.cokernelLength D (stepDifferentialMap F k K hk π hker hπ G) <
      TorsionComparison.kernelLength D (stepDifferentialMap F k K hk π hker hπ G) := by
  have h := step_identityDefect_balance F k K hk π hker hπ G D
  omega

/-- The non-strict comparison retains the same two exact length contributions. -/
theorem step_identityDefect_le_iff :
    (step F k K hk π hker hπ G).identityDefect D ≤ G.identityDefect D ↔
    TorsionComparison.cokernelLength D (stepDifferentialMap F k K hk π hker hπ G) ≤
      TorsionComparison.kernelLength D (stepDifferentialMap F k K hk π hker hπ G) := by
  have h := step_identityDefect_balance F k K hk π hker hπ G D
  omega

end LocalDensityMass.AffineEtaleReduction.Chain
