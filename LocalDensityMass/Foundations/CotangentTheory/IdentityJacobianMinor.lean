import LocalDensityMass.Foundations.CotangentTheory.IdentityPresentationJacobian
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Independent defining equations and a nonvanishing coordinate minor.
These are the equation data for a smooth ambient chart. No chart or length
estimate is supplied as a hypothesis or inferred from the minor alone. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.IdentityJacobianMinor
universe u v w

/-- A finite family contains an indexed basis of its span. -/
theorem finite_spanning_selection {k : Type u} [Field k] {V : Type v}
    [AddCommGroup V] [Module k V] {ι : Type w} [Finite ι] (v : ι → V) :
    ∃ (r : ℕ) (a : Fin r ↪ ι), LinearIndependent k (v ∘ a) ∧
      Submodule.span k (Set.range (v ∘ a)) = Submodule.span k (Set.range v) ∧
      r = Module.finrank k (Submodule.span k (Set.range v)) := by
  classical
  obtain ⟨s, a, ha, hs, hl⟩ := exists_linearIndependent' k v
  letI : Finite s := Finite.of_injective a ha
  letI : Fintype s := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  let b : Fin (Fintype.card s) ↪ ι := ⟨a ∘ e, ha.comp e.injective⟩
  have hb : LinearIndependent k (v ∘ b) := hl.comp e e.injective
  have hsp : Submodule.span k (Set.range (v ∘ b)) = Submodule.span k (Set.range v) := by
    have he : Set.range (v ∘ b) = Set.range (v ∘ a) := by
      change Set.range ((v ∘ a) ∘ e) = Set.range (v ∘ a)
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, rfl⟩ := e.surjective i
        exact ⟨j, rfl⟩
    rw [he]
    exact hs
  refine ⟨_, b, hb, hsp, ?_⟩
  have h := Module.finrank_eq_card_basis (Module.Basis.span hb)
  rw [hsp] at h
  simpa only [Fintype.card_fin] using h.symm

/-- Independent matrix rows have coordinate columns with nonzero square minor. -/
theorem independent_rows_minor {k : Type u} [Field k] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) k) (hM : LinearIndependent k M.row) :
    ∃ c : Fin r ↪ Fin n, Matrix.det (fun i j => M i (c j)) ≠ 0 := by
  classical
  obtain ⟨s, c, hc, hsp, hcard⟩ := finite_spanning_selection (k := k) M.col
  have hs : s = r := by
    rw [← M.rank_eq_finrank_span_cols, hM.rank_matrix, Fintype.card_fin] at hcard
    exact hcard
  clear hcard
  subst s
  have hu := (Matrix.linearIndependent_cols_iff_isUnit
    (A := (fun i j => M i (c j) : Matrix (Fin r) (Fin r) k))).mp hc
  exact ⟨c, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)⟩

variable {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
variable {n : ℕ} (G : Algebra.Generators A R (Fin n)) [IsNoetherianRing A]
variable (k : Type w) [Field k] [Algebra R k]
open IdentityPresentationJacobian

/-- Independent equation rows span the same differential kernel and have a nonzero minor. -/
theorem equation_minor :
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1) (c : Fin r ↪ Fin n),
      LinearIndependent k (fun i => row G k (a i)) ∧
      Submodule.span k (Set.range (fun i => row G k (a i))) =
        LinearMap.ker (differential G k) ∧
      Matrix.det (fun i j => row G k (a i) (c j)) ≠ 0 ∧
      r + Module.finrank k (k ⊗[R] Ω[R⁄A]) = n := by
  classical
  obtain ⟨r, a, ha, hsp, hcard⟩ := finite_spanning_selection (k := k) (row G k)
  have hspan : Submodule.span k (Set.range (fun i => row G k (a i))) =
      LinearMap.range (jacobian G k) := by
    rw [jacobian, Finsupp.range_linearCombination]
    exact hsp
  let e := Finsupp.linearEquivFunOnFinite k k (Fin n)
  have hi : LinearIndependent k (fun i j => row G k (a i) j) := by
    exact ha.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨c, hc⟩ := independent_rows_minor (fun i j => row G k (a i) j) hi
  refine ⟨r, a, c, ha, hspan.trans (range_jacobian_eq_ker G k), hc, ?_⟩
  have hr : r = Module.finrank k (LinearMap.range (jacobian G k)) := by
    rw [jacobian, Finsupp.range_linearCombination]
    exact hcard
  rw [hr]
  exact rank_balance G k

/-- The selected polynomial minor consists of partial derivatives of genuine equations. -/
def polynomialMinor {r : ℕ} (a : Fin r ↪ Fin (equations G).1) (c : Fin r ↪ Fin n) :
    G.Ring := Matrix.det (fun i j => MvPolynomial.pderiv (c j) (equation G (a i)).val)

/-- Evaluation of the polynomial minor is the same scalar Jacobian determinant. -/
theorem polynomialMinor_eval {r : ℕ} (a : Fin r ↪ Fin (equations G).1) (c : Fin r ↪ Fin n) :
    algebraMap R k (MvPolynomial.aeval G.val (polynomialMinor G a c)) =
      Matrix.det (fun i j => row G k (a i) (c j)) := by
  classical
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) A) :=
    fun i j => MvPolynomial.pderiv (c j) (equation G (a i)).val
  let f : MvPolynomial (Fin n) A →+* k :=
    (algebraMap R k).comp (MvPolynomial.aeval G.val).toRingHom
  change f (Matrix.det M) = _
  calc
    f (Matrix.det M) = Matrix.det (M.map f) := f.map_det M
    _ = _ := by
      congr 1
      ext i j
      rw [row_apply]
      rfl

end LocalDensityMass.IdentityJacobianMinor

namespace LocalDensityMass.AffineEtaleReduction
open IdentityPresentationJacobian IdentityJacobianMinor
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (R : Type u) [CommRing R] [Algebra A R] [Algebra.FiniteType A R]
variable [CategoryTheory.GrpObj (affine (A := A) R)]
variable (k : Type u) [Field k] [Algebra A k]

/-- Same affine group supplies independent A-equations and a nonzero identity minor. -/
theorem identity_jacobian_minor :
    letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A R).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A R).1),
      LinearIndependent k (fun i => row G k (a i)) ∧
      Submodule.span k (Set.range (fun i => row G k (a i))) = LinearMap.ker (differential G k) ∧
      algebraMap R k (MvPolynomial.aeval G.val (polynomialMinor G a c)) ≠ 0 ∧
      r + Module.finrank k (k ⊗[A] identityDifferential (A := A) R) =
        (SmoothCenterPresentation.finiteGenerators A R).1 := by
  letI : Algebra R k := (scalarIdentityPoint (A := A) R k).toAlgebra
  obtain ⟨r, a, c, ha, hs, hc, hr⟩ := equation_minor
    (SmoothCenterPresentation.finiteGenerators A R).2 k
  refine ⟨r, a, c, ha, hs, ?_, ?_⟩
  · rwa [polynomialMinor_eval]
  · rwa [(scalarIdentityCotangentEquiv (A := A) R k).finrank_eq] at hr
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
open scoped TensorProduct
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Stages derive equation/coordinate selection and a nonzero residue identity minor. -/
theorem geometricDilatationStage_identityJacobian_minor
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      LinearIndependent κ (fun i => row G κ (a i)) ∧
      Submodule.span κ (Set.range (fun i => row G κ (a i))) = LinearMap.ker (differential G κ) ∧
      algebraMap B.carrier κ (MvPolynomial.aeval G.val (polynomialMinor G a c)) ≠ 0 ∧
      r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
        (SmoothCenterPresentation.finiteGenerators A B.carrier).1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact identity_jacobian_minor (A := A) (L.geometricDilatationStage D m).carrier κ

/-- The same selected polynomial minor has a unit value in A at the source counit. -/
theorem geometricDilatationStage_identityJacobian_unitMinor
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      LinearIndependent κ (fun i => row G κ (a i)) ∧
      Submodule.span κ (Set.range (fun i => row G κ (a i))) = LinearMap.ker (differential G κ) ∧
      IsUnit (counit (A := A) B.carrier (MvPolynomial.aeval G.val (polynomialMinor G a c))) ∧
      r + Module.finrank κ (κ ⊗[A] identityDifferential (A := A) B.carrier) =
        (SmoothCenterPresentation.finiteGenerators A B.carrier).1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := L.geometricDilatationStage D m
  letI : Algebra B.carrier κ := (scalarIdentityPoint (A := A) B.carrier κ).toAlgebra
  obtain ⟨r, a, c, ha, hs, hc, hr⟩ := L.geometricDilatationStage_identityJacobian_minor D m
  refine ⟨r, a, c, ha, hs, ?_, hr⟩
  have hu : ∀ x : A, D.reduction x ≠ 0 ↔ IsUnit x := by
    intro x
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    rfl
  apply (hu _).mp
  exact hc

end LocalDensityMass.BasedLattice
