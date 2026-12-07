import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! Exact basis presentation for the restricted PBW step in Milne 14.43.
The basis may be infinite. No normal form or independence is assumed. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.FrobeniusEnvelopingBasis
open FrobeniusEnvelopingAlgebra
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)

include hF in
/-- Compatibility on a basis implies the entire Frobenius relation for every vector. -/
theorem compatible_of_basis {T : Type u} [CommRing T] [Algebra k T]
    (f : M →ₗ[k] T) (hb : ∀ i, f (F (b i)) = f (b i)^2) :
    ∀ m, f (F m) = f m^2 := by
  have htwo : (2 : T) = 0 := by
    have h := congrArg (algebraMap k T) (CharP.ofNat_eq_zero k 2)
    simpa only [map_ofNat,map_zero] using h
  let S : Submodule k M :=
    { carrier := {m | f (F m) = f m^2}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change f (F x) = f x^2 at hx
        change f (F y) = f y^2 at hy
        change f (F (x+y)) = f (x+y)^2
        simp only [map_add,hx,hy,add_sq,htwo,zero_mul,add_zero]
      smul_mem' := by
        intro c m hm
        change f (F m) = f m^2 at hm
        change f (F (c • m)) = f (c • m)^2
        rw [hF,map_smul,map_smul,hm]
        simp only [Algebra.smul_def,mul_pow,map_pow] }
  have htop : (⊤ : Submodule k M) ≤ S := by
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)
  exact fun m => htop (Submodule.mem_top)

def basisRelations : Ideal (SymmetricAlgebra k M) :=
  Ideal.span (Set.range fun i => SymmetricAlgebra.ι k M (F (b i)) -
    SymmetricAlgebra.ι k M (b i)^2)

include hF in
/-- Equality of whole ideals, including all nilpotents and all basis indices. -/
theorem relations_eq_basis : relations k M F = basisRelations F b := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    let q := Ideal.Quotient.mkₐ k (basisRelations F b)
    let f := q.toLinearMap.comp (SymmetricAlgebra.ι k M)
    have hb : ∀ i, f (F (b i)) = f (b i)^2 := by
      intro i
      apply sub_eq_zero.mp
      change q (SymmetricAlgebra.ι k M (F (b i))) - q (SymmetricAlgebra.ι k M (b i))^2 = 0
      rw [← map_pow,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    rintro _ ⟨m,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (SymmetricAlgebra.ι k M (F m) - SymmetricAlgebra.ι k M m^2) = 0
    rw [map_sub,map_pow]
    exact sub_eq_zero.mpr (compatible_of_basis F hF b f hb m)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨b i,rfl⟩

/-- Literal finite linear polynomial for F on the chosen basis vector. -/
def linearImage (i : I) : MvPolynomial I k :=
  b.constr k MvPolynomial.X (F (b i))

theorem linearImage_coefficients (i : I) :
    linearImage F b i = (b.repr (F (b i))).sum (fun j c => c • MvPolynomial.X j) :=
  b.constr_apply k MvPolynomial.X _

def polynomialRelations : Ideal (MvPolynomial I k) :=
  Ideal.span (Set.range fun i => linearImage F b i - MvPolynomial.X i^2)

include hF in
theorem polynomialRelations_eq_map : polynomialRelations F b =
    (relations k M F).map (SymmetricAlgebra.equivMvPolynomial b).toRingHom := by
  rw [relations_eq_basis F hF b,basisRelations,Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  change linearImage F b i - MvPolynomial.X i^2 =
    (SymmetricAlgebra.equivMvPolynomial b)
      (SymmetricAlgebra.ι k M (F (b i)) - SymmetricAlgebra.ι k M (b i)^2)
  rw [map_sub,map_pow,SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact congrArg (fun p => p - MvPolynomial.X i^2)
    (SymmetricAlgebra.lift_ι_apply (b.constr k MvPolynomial.X) (F (b i))).symm

/-- Both quotient maps. This is a presentation, not a PBW basis. -/
def polynomialEquiv : Coordinate k M F ≃ₐ[k] MvPolynomial I k ⧸ polynomialRelations F b :=
  Ideal.quotientEquivAlg (relations k M F) (polynomialRelations F b)
    (SymmetricAlgebra.equivMvPolynomial b) (polynomialRelations_eq_map F hF b)

theorem polynomialEquiv_generator (m : M) :
    polynomialEquiv F hF b (generator k M F m) =
      Ideal.Quotient.mk (polynomialRelations F b) (b.constr k MvPolynomial.X m) := by
  change Ideal.Quotient.mk _ ((SymmetricAlgebra.equivMvPolynomial b) (SymmetricAlgebra.ι k M m)) = _
  exact congrArg (Ideal.Quotient.mk (polynomialRelations F b))
    (SymmetricAlgebra.lift_ι_apply (b.constr k MvPolynomial.X) m)

theorem polynomialEquiv_basis (i : I) :
    polynomialEquiv F hF b (generator k M F (b i)) =
      Ideal.Quotient.mk (polynomialRelations F b) (MvPolynomial.X i) := by
  rw [polynomialEquiv_generator,Module.Basis.constr_basis]

theorem polynomialEquiv_symm_variable (i : I) :
    (polynomialEquiv F hF b).symm
      (Ideal.Quotient.mk (polynomialRelations F b) (MvPolynomial.X i)) = generator k M F (b i) :=
  (polynomialEquiv F hF b).injective (by rw [AlgEquiv.apply_symm_apply,polynomialEquiv_basis])

theorem polynomialEquiv_left_inverse (x : Coordinate k M F) :
    (polynomialEquiv F hF b).symm (polynomialEquiv F hF b x) = x :=
  (polynomialEquiv F hF b).symm_apply_apply x

theorem polynomialEquiv_right_inverse (x : MvPolynomial I k ⧸ polynomialRelations F b) :
    polynomialEquiv F hF b ((polynomialEquiv F hF b).symm x) = x :=
  (polynomialEquiv F hF b).apply_symm_apply x

/-- The square rewrite uses the entire finite support of F(b_i). -/
theorem variable_square (i : I) :
    (Ideal.Quotient.mkₐ k (polynomialRelations F b) (MvPolynomial.X i))^2 =
      (b.repr (F (b i))).sum (fun j c =>
        c • Ideal.Quotient.mkₐ k (polynomialRelations F b) (MvPolynomial.X j)) := by
  let q := Ideal.Quotient.mkₐ k (polynomialRelations F b)
  have h : q (linearImage F b i) - q (MvPolynomial.X i)^2 = 0 := by
    rw [← map_pow,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  rw [← sub_eq_zero.mp h,linearImage_coefficients]
  simp only [Finsupp.sum,map_sum,map_smul]
  rfl

end LocalDensityMass.FrobeniusEnvelopingBasis
