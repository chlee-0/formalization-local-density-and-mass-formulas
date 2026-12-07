import LocalDensityMass.Geometry.Smoothening.SmoothCenterPresentation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Finite defining equations of A-polynomial presentations and their
Jacobian at a scalar point. Right-exact tensor base change identifies
its image with the differential kernel, even for nonflat scalar targets.
The field case gives exact rank accounting, not a torsion-length estimate. -/
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace LocalDensityMass.IdentityPresentationJacobian
universe u v w
variable {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
variable {N : ℕ} (G : Algebra.Generators A R (Fin N))
variable [IsNoetherianRing A]

/-- Defining equations are chosen from the polynomial kernel. -/
def equations : Σ m : ℕ, {g : Fin m → G.Ring // Ideal.span (Set.range g) = G.ker} := by
  letI : IsNoetherianRing G.Ring := inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin N) A))
  let h := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian G.ker)
  exact ⟨h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec⟩⟩

/-- Every chosen equation belongs to the same kernel. -/
def equation (i : Fin (equations G).1) : G.toExtension.ker :=
  ⟨(equations G).2.val i, (equations G).2.property.le (Ideal.subset_span ⟨i, rfl⟩)⟩

/-- These equation classes span the conormal module. -/
theorem equation_classes_span :
    Submodule.span R (Set.range (fun i => Algebra.Extension.Cotangent.mk (equation G i))) = ⊤ :=
by
  let g := (equations G).2.val
  have hg : Ideal.span (Set.range g) = G.toExtension.ker := (equations G).2.property
  exact Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker (P := G.toExtension) g hg

variable (T : Type w) [CommRing T] [Algebra R T]

/-- Polynomial differentials have the literal scalar-extended coordinate basis. -/
def coordinateBasis : Module.Basis (Fin N) T (T ⊗[R] G.toExtension.CotangentSpace) :=
  G.cotangentSpaceBasis.baseChange T

/-- The differential of an equation in polynomial coordinates. -/
def row (i : Fin (equations G).1) : Fin N →₀ T :=
  (coordinateBasis G T).repr
    (1 ⊗ₜ[R] G.toExtension.cotangentComplex (Algebra.Extension.Cotangent.mk (equation G i)))

/-- Each coefficient is the point evaluation of a partial derivative. -/
theorem row_apply (i : Fin (equations G).1) (j : Fin N) :
    row G T i j = algebraMap R T (MvPolynomial.aeval G.val
      (MvPolynomial.pderiv j (equation G i).val)) := by
  simp only [row, coordinateBasis, Module.Basis.baseChange_repr_tmul,
    Algebra.Extension.cotangentComplex_mk, Algebra.Generators.cotangentSpaceBasis_repr_one_tmul,
    Algebra.smul_def, mul_one]

/-- Finite linear combinations of the genuine Jacobian rows. -/
def jacobian : (Fin (equations G).1 →₀ T) →ₗ[T] (Fin N →₀ T) :=
  Finsupp.linearCombination T (row G T)

/-- The differential quotient map at the supplied scalar point. -/
def differential : (Fin N →₀ T) →ₗ[T] (T ⊗[R] Ω[R⁄A]) :=
  G.toExtension.toKaehler.baseChange T ∘ₗ (coordinateBasis G T).repr.symm.toLinearMap

/-- Conormal classes still span after arbitrary scalar base change. -/
theorem tensor_equation_classes_span :
    Submodule.span T (Set.range (fun i =>
      (1 ⊗ₜ[R] Algebra.Extension.Cotangent.mk (equation G i) : T ⊗[R] G.toExtension.Cotangent))) = ⊤ := by
  have h := congrArg (fun p : Submodule R G.toExtension.Cotangent => p.baseChange T)
    (equation_classes_span G)
  simpa only [Submodule.baseChange_span, Submodule.baseChange_top,
    ← Set.range_comp, Function.comp_def, TensorProduct.mk_apply] using h

/-- All ambient point differential relations come from the finite equations. -/
theorem range_jacobian_eq_ker : LinearMap.range (jacobian G T) = LinearMap.ker (differential G T) := by
  let f := G.toExtension.cotangentComplex.baseChange T
  let b := (coordinateBasis G T).repr.toLinearMap
  have hspan := tensor_equation_classes_span G T
  have hr : LinearMap.range (jacobian G T) = LinearMap.range (b ∘ₗ f) := by
    rw [jacobian, Finsupp.range_linearCombination, ← Submodule.map_top (b ∘ₗ f), ← hspan,
      Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, LinearMap.comp_apply, b, f, row]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have he : Function.Exact f (G.toExtension.toKaehler.baseChange T) := by
    exact _root_.lTensor_exact T G.toExtension.exact_cotangentComplex_toKaehler
      G.toExtension.toKaehler_surjective
  rw [hr, LinearMap.range_comp, ← he.linearMap_ker_eq]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, differential, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (G.toExtension.toKaehler.baseChange T)
      ((coordinateBasis G T).repr.symm ((coordinateBasis G T).repr y)) = 0
    rwa [(coordinateBasis G T).repr.symm_apply_apply]
  · intro hx
    exact ⟨(coordinateBasis G T).repr.symm x, hx,
      (coordinateBasis G T).repr.apply_symm_apply x⟩

omit [IsNoetherianRing A] in
/-- The point differential map is surjective, with no target flatness. -/
theorem differential_surjective : Function.Surjective (differential G T) :=
  (LinearMap.lTensor_surjective T G.toExtension.toKaehler_surjective).comp
    (coordinateBasis G T).repr.symm.surjective

/-- Field rank accounting uses the Jacobian image and point cotangent space. -/
theorem rank_balance (k : Type w) [Field k] [Algebra R k] :
    Module.finrank k (LinearMap.range (jacobian G k)) +
      Module.finrank k (k ⊗[R] Ω[R⁄A]) = N := by
  have h := LinearMap.finrank_range_add_finrank_ker (differential G k)
  rw [LinearMap.range_eq_top.mpr (differential_surjective G k), finrank_top,
    ← range_jacobian_eq_ker G k] at h
  have hd : Module.finrank k (Fin N →₀ k) = N := by
    simpa only [Fintype.card_fin] using
      Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis (Fin N) k (Fin N →₀ k))
  rw [hd] at h
  exact (Nat.add_comm _ _).trans h

end LocalDensityMass.IdentityPresentationJacobian

namespace LocalDensityMass.AffineEtaleReduction
open CategoryTheory AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]

/-- The scalar identity point is the group counit followed by the scalar map. -/
def scalarIdentityPoint : R →ₐ[A] k := (Algebra.ofId A k).comp (counit (A := A) R)

/-- At the same scalar identity, the point cotangent is the residue identity module. -/
def scalarIdentityCotangentEquiv :
    letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
    letI : IsScalarTower A R k := IsScalarTower.of_algebraMap_eq'
      ((scalarIdentityPoint (A := A) R k).comp_algebraMap).symm
    k ⊗[R] Ω[R⁄A] ≃ₗ[k] k ⊗[A] identityDifferential (A := A) R := by
  letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
  letI : IsScalarTower A R k := IsScalarTower.of_algebraMap_eq'
    ((scalarIdentityPoint (A := A) R k).comp_algebraMap).symm
  exact ((invariantDifferentialEquiv R).baseChange R k _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A R k k (identityDifferential (A := A) R))

variable [IsNoetherianRing A] [Algebra.FiniteType A R]
/-- Group finite type internally supplies the A-presentation and finite Jacobian exactness. -/
theorem identity_jacobian_exact :
    letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A R).2
    LinearMap.range (IdentityPresentationJacobian.jacobian G k) =
      LinearMap.ker (IdentityPresentationJacobian.differential G k) := by
  letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
  exact IdentityPresentationJacobian.range_jacobian_eq_ker _ _

/-- Identity rank accounting uses the same identity module and finite A-equations. -/
theorem identity_jacobian_rank :
    letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A R).2
    Module.finrank k (LinearMap.range (IdentityPresentationJacobian.jacobian G k)) +
      Module.finrank k (k ⊗[A] identityDifferential (A := A) R) =
        (SmoothCenterPresentation.finiteGenerators A R).1 := by
  letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
  have h := IdentityPresentationJacobian.rank_balance
    (SmoothCenterPresentation.finiteGenerators A R).2 k
  rw [(scalarIdentityCotangentEquiv (A := A) R k).finrank_eq] at h
  exact h
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives exactness of its finite A-presentation at identity. -/
theorem geometricDilatationStage_identityJacobian_exact
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    LinearMap.range (IdentityPresentationJacobian.jacobian G κ) =
      LinearMap.ker (IdentityPresentationJacobian.differential G κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact identity_jacobian_exact (A := A) (L.geometricDilatationStage D m).carrier κ

/-- Every stage derives the exact Jacobian/residue-identity rank balance. -/
theorem geometricDilatationStage_identityJacobian_rank
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    Module.finrank κ (LinearMap.range (IdentityPresentationJacobian.jacobian G κ)) +
      Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
        (SmoothCenterPresentation.finiteGenerators A B.carrier).1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact identity_jacobian_rank (A := A) (L.geometricDilatationStage D m).carrier κ
end LocalDensityMass.BasedLattice
