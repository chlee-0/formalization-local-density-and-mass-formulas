import LocalDensityMass.Geometry.Smoothening.IdentityAugmentationCotangent
import LocalDensityMass.Foundations.CotangentTheory.IdentityDifferentialLength

/-! Identity differential ranges across saturated divided-coordinate steps.
Polynomial quotient coordinates generate the successor; multiplying its identity
module by π lands in the old differential image. This is a cokernel statement,
not a permissibility or strict torsion-length decrease assertion. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace LocalDensityMass.AffineDilatation
universe u
variable {A : Type u} [CommRing A]
variable (F : Type u) [Field F] [Algebra A F]
variable (R : Type u) [CommRing R] [Algebra A R]
variable (π : A) {σ : Type} (g : σ → R)

/-- The polynomial map onto the same saturated successor. -/
def polynomialMap : MvPolynomial σ R →ₐ[A] Ring A F R π g :=
  (saturation A F R π g).comp (quotient A R π g)

theorem polynomialMap_surjective : Function.Surjective (polynomialMap F R π g) :=
  (FlatClosure.quotientMap_surjective A F (Presentation A R π g)).comp
    (Ideal.Quotient.mkₐ_surjective A (ideal A R π g))

@[simp] theorem polynomialMap_C (r : R) :
    polynomialMap F R π g (MvPolynomial.C r) = comparison A F R π g r := rfl

@[simp] theorem polynomialMap_X (j : σ) :
    polynomialMap F R π g (MvPolynomial.X j) = coordinate A F R π g j := rfl

open AffineEtaleReduction
variable (ε : R →ₐ[A] A) (εS : Ring A F R π g →ₐ[A] A)
variable (hε : εS.comp (comparison A F R π g) = ε)

/-- All successor identity differentials lie in any submodule containing the
old-coordinate and divided-coordinate differentials. -/
theorem d_mem_of_coordinates (P : Submodule A (IdentityDifferential.Module (Ring A F R π g) εS))
    (hR : ∀ r, IdentityDifferential.d (Ring A F R π g) εS (comparison A F R π g r) ∈ P)
    (hX : ∀ j, IdentityDifferential.d (Ring A F R π g) εS (coordinate A F R π g j) ∈ P)
    (s : Ring A F R π g) : IdentityDifferential.d (Ring A F R π g) εS s ∈ P := by
  obtain ⟨p, rfl⟩ := polynomialMap_surjective F R π g s
  induction p using MvPolynomial.induction_on with
  | C r => exact hR r
  | add p q hp hq =>
    rw [map_add, IdentityDifferential.d_add]
    exact P.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, IdentityDifferential.d_mul]
    exact P.add_mem (P.smul_mem _ (hX j)) (P.smul_mem _ hp)

/-- The old differential image and the divided-coordinate differentials
span the whole successor identity module. -/
theorem range_sup_coordinates :
    LinearMap.range (IdentityDifferential.map R ε εS (comparison A F R π g) hε) ⊔
      Submodule.span A (Set.range (fun j =>
        IdentityDifferential.d (Ring A F R π g) εS (coordinate A F R π g j))) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← IdentityDifferential.span_range_d (Ring A F R π g) εS]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  apply d_mem_of_coordinates F R π g εS
  · intro r
    apply Submodule.mem_sup_left
    exact ⟨IdentityDifferential.d R ε r, IdentityDifferential.map_d R ε εS _ hε r⟩
  · intro j
    apply Submodule.mem_sup_right
    exact Submodule.subset_span ⟨j, rfl⟩

/-- The differential image contains π times every successor differential. -/
theorem pi_smul_d_mem_range (s : Ring A F R π g) :
    π • IdentityDifferential.d (Ring A F R π g) εS s ∈
      LinearMap.range (IdentityDifferential.map R ε εS (comparison A F R π g) hε) := by
  obtain ⟨p, rfl⟩ := polynomialMap_surjective F R π g s
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨π • IdentityDifferential.d R ε r, ?_⟩
    rw [map_smul, IdentityDifferential.map_d]
    rfl
  | add p q hp hq =>
    rw [map_add, IdentityDifferential.d_add, smul_add]
    exact (LinearMap.range _).add_mem hp hq
  | mul_X p j hp =>
    have hj : π • IdentityDifferential.d (Ring A F R π g) εS
        (coordinate A F R π g j) ∈ LinearMap.range
          (IdentityDifferential.map R ε εS (comparison A F R π g) hε) := by
      refine ⟨IdentityDifferential.d R ε (g j), ?_⟩
      exact IdentityDifferential.map_d_division R ε εS _ hε π (g j) _
        (coordinate_relation A F R π g j).symm
    rw [map_mul, IdentityDifferential.d_mul, smul_add, smul_comm π,
      smul_comm π (εS (polynomialMap F R π g (MvPolynomial.X j)))]
    exact (LinearMap.range _).add_mem ((LinearMap.range _).smul_mem _ hj)
      ((LinearMap.range _).smul_mem _ hp)

/-- Multiplication by π on the literal successor module factors through the old image. -/
theorem pi_smul_mem_range (x : IdentityDifferential.Module (Ring A F R π g) εS) :
    π • x ∈ LinearMap.range
      (IdentityDifferential.map R ε εS (comparison A F R π g) hε) := by
  have hx : x ∈ Submodule.span A (Set.range (IdentityDifferential.d (Ring A F R π g) εS)) := by
    rw [IdentityDifferential.span_range_d]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact pi_smul_d_mem_range F R π g ε εS hε s
  | zero => simp
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact (LinearMap.range _).add_mem hx hy
  | smul a x _ hx =>
    rw [smul_comm π a]
    exact (LinearMap.range _).smul_mem a hx

/-- The literal differential cokernel is annihilated by π. -/
theorem cokernel_pi_smul (x : IdentityDifferential.Module (Ring A F R π g) εS ⧸
    LinearMap.range (IdentityDifferential.map R ε εS (comparison A F R π g) hε)) :
    π • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact pi_smul_mem_range F R π g ε εS hε y

/-- The augmentation-square quotient satisfies the same range inclusion. -/
theorem cotangent_pi_smul_mem_range (x :
    (IdentityDifferential.augmentationIdeal (Ring A F R π g) εS).Cotangent) :
    π • x ∈ LinearMap.range
      (IdentityDifferential.cotangentMap R ε εS (comparison A F R π g) hε) := by
  let e := IdentityDifferential.cotangentEquiv (Ring A F R π g) εS
  obtain ⟨y, hy⟩ := pi_smul_mem_range F R π g ε εS hε (e.symm x)
  refine ⟨IdentityDifferential.cotangentEquiv R ε y, ?_⟩
  have hn := LinearMap.congr_fun
    (IdentityDifferential.cotangentEquiv_natural R ε εS (comparison A F R π g) hε) y
  change e (IdentityDifferential.map R ε εS (comparison A F R π g) hε y) =
    IdentityDifferential.cotangentMap R ε εS (comparison A F R π g) hε
      (IdentityDifferential.cotangentEquiv R ε y) at hn
  rw [← hn, hy, map_smul, e.apply_symm_apply]

end LocalDensityMass.AffineDilatation

open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AffineEtaleReduction.Chain
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- Every subgroup successor has its differential cokernel killed by π;
the group comparison derives augmentation compatibility internally. -/
theorem stepDifferentialMap_pi_smul_mem_range
    (x : identityDifferential (A := A) (step F k K hk π hker hπ G).carrier) :
    π • x ∈ LinearMap.range (stepDifferentialMap F k K hk π hker hπ G) := by
  letI : IsMonHom (affineMap (stepMap F k K hk π hker hπ G)) :=
    stepMap_isMonHom F k K hk π hker hπ G
  unfold stepDifferentialMap identityDifferentialMap
  exact AffineDilatation.pi_smul_mem_range F G.carrier π
    (Dilatation.generators (A := A) G.carrier k K)
    (counit (A := A) G.carrier) (counit (A := A) (step F k K hk π hker hπ G).carrier)
    (counit_comp G.carrier (stepMap F k K hk π hker hπ G)) x

/-- The zero-stage identity differential comparison is the identity. -/
theorem coordinateDifferentialMap_zero :
    coordinateDifferentialMap F k K hk π hker hπ G 0 = LinearMap.id := by
  apply IdentityDifferential.linearMap_ext G.carrier (counit (A := A) G.carrier)
  intro r
  rw [coordinateDifferentialMap_d]
  rfl

/-- The literal finite comparison's differential cokernel is killed by π^m. -/
theorem coordinateDifferentialMap_pow_smul_mem_range (m : ℕ)
    (x : stageIdentityDifferential F k K hk π hker hπ G m) :
    π ^ m • x ∈ LinearMap.range (coordinateDifferentialMap F k K hk π hker hπ G m) := by
  induction m with
  | zero =>
    refine ⟨x, ?_⟩
    have hx : coordinateDifferentialMap F k K hk π hker hπ G 0 x = x :=
      LinearMap.congr_fun (coordinateDifferentialMap_zero F k K hk π hker hπ G) x
    have hs : π ^ 0 • x = x :=
      (congrArg (fun a : A => a • x) (pow_zero π)).trans (one_smul A x)
    exact hx.trans hs.symm
  | succ m ih =>
    obtain ⟨y, hy⟩ := stepDifferentialMap_pi_smul_mem_range F k K hk π hker hπ
      (stage F k K hk π hker hπ G m) x
    obtain ⟨z, hz⟩ := ih y
    refine ⟨z, ?_⟩
    rw [← coordinateDifferentialMap_succ]
    change stepDifferentialMap F k K hk π hker hπ (stage F k K hk π hker hπ G m)
      (coordinateDifferentialMap F k K hk π hker hπ G m z) = π ^ (m + 1) • x
    rw [hz, map_smul, hy]
    exact (smul_smul (π ^ m) π x).trans
      (congrArg (fun a : A => a • x) (pow_succ π m).symm)

/-- The whole finite-chain cokernel has its uniformizer-power annihilator. -/
theorem coordinateDifferentialMap_cokernel_pow_smul (m : ℕ)
    (x : stageIdentityDifferential F k K hk π hker hπ G m ⧸
      LinearMap.range (coordinateDifferentialMap F k K hk π hker hπ G m)) :
    π ^ m • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact coordinateDifferentialMap_pow_smul_mem_range F k K hk π hker hπ G m y

end LocalDensityMass.AffineEtaleReduction.Chain

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

/-- The finite comparison on identity modules, starting at the
same existing first saturated subgroup stage. -/
def geometricDilatationStage_identityDifferentialMap (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :
    identityDifferential (A := A) (L.geometricDilatationStage D 0).carrier →ₗ[A]
      identityDifferential (A := A) (L.geometricDilatationStage D m).carrier := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Chain.coordinateDifferentialMap F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m

/-- The same stage comparison has differential cokernel killed
by the corresponding uniformizer power, with no range or division witness supplied. -/
theorem geometricDilatationStage_identityDifferentialMap_pow_smul_mem_range
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (x : identityDifferential (A := A) (L.geometricDilatationStage D m).carrier) :
    D.uniformizer ^ m • x ∈ LinearMap.range (L.geometricDilatationStage_identityDifferentialMap D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  exact Chain.coordinateDifferentialMap_pow_smul_mem_range F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D 0) m x

/-- The cokernel of the finite comparison's differential. -/
abbrev geometricDilatationStage_identityDifferentialCokernel (L : BasedLattice A F n)
    (D : DyadicBase A κ) (m : ℕ) :=
  identityDifferential (A := A) (L.geometricDilatationStage D m).carrier ⧸
    LinearMap.range (L.geometricDilatationStage_identityDifferentialMap D m)

/-- Residue/DVR data make this cokernel finite, including stage zero. -/
theorem geometricDilatationStage_identityDifferentialCokernel_finite
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Finite (L.geometricDilatationStage_identityDifferentialCokernel D m) := by
  let M := L.geometricDilatationStage_identityDifferentialCokernel D m
  have h (x : M) : D.uniformizer ^ m • x = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact L.geometricDilatationStage_identityDifferentialMap_pow_smul_mem_range D m y
  letI := torsion_finite (M := M) D
  apply Finite.of_surjective (fun x : Submodule.torsion A M => (x : M))
  intro x
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨D.uniformizer ^ m, mem_nonZeroDivisors_iff_ne_zero.mpr
    (pow_ne_zero m D.uniformizer_irreducible.ne_zero)⟩, ?_⟩
  exact h x

/-- The same cokernel has finite A-module length, with no length witness. -/
theorem geometricDilatationStage_identityDifferentialCokernel_length_ne_top
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    _root_.Module.length A (L.geometricDilatationStage_identityDifferentialCokernel D m) ≠ ⊤ := by
  letI := L.geometricDilatationStage_identityDifferentialCokernel_finite D m
  letI : IsArtinian A (L.geometricDilatationStage_identityDifferentialCokernel D m) :=
    isArtinian_of_finite
  exact _root_.Module.length_ne_top

end LocalDensityMass.BasedLattice
