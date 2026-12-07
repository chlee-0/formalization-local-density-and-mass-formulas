import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusSkewModule
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingGeneratorInjection
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingQuotient
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite primitive algebra generators generate the same skew module,
once the same canonical evaluation is injective. No finite k-dimension. -/
noncomputable section
namespace LocalDensityMass.PrimitiveFrobeniusFiniteGeneration
open PrimitiveFrobeniusCoordinates PrimitiveEnvelopingEvaluation
open scoped PrimitiveFrobeniusSkewModule
universe u
variable {k R : Type u} [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]

/-- Restrict a skew submodule by its constant action. -/
def scalarSubmodule (N : Submodule (SkewPolynomial k) (Carrier k R)) : Submodule k (Carrier k R) where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' c m hm := by
    change c • m ∈ N
    have h := N.smul_mem (SkewPolynomial.C c) hm
    simpa only [PrimitiveFrobeniusSkewModule.constant_smul] using h

theorem scalarSubmodule_frobenius (N : Submodule (SkewPolynomial k) (Carrier k R))
    (m : Carrier k R) (hm : m ∈ scalarSubmodule N) :
    frobenius k R m ∈ scalarSubmodule N := by
  change frobenius k R m ∈ N
  have h := N.smul_mem SkewPolynomial.X hm
  simpa only [PrimitiveFrobeniusSkewModule.variable_smul] using h

variable {J : Type} (r : J → Carrier k R)
  (hg : Algebra.adjoin k (Set.range fun j => (r j : R)) = ⊤)
  (he : Function.Injective (evaluation k R))

include hg he in
/-- Every F-stable linear submodule containing the algebra
generators is the whole primitive module. Quotient Frobenius and PBW
generator injection supply the conclusion, not a quotient certificate. -/
theorem stable_submodule_eq_top (N : Submodule k (Carrier k R))
    (hN : ∀ m ∈ N, frobenius k R m ∈ N) (hr : ∀ j, r j ∈ N) : N = ⊤ := by
  let F := frobenius k R
  let hF := frobenius_smul k R
  let Q := (Carrier k R) ⧸ N
  let FQ := FrobeniusEnvelopingQuotient.quotientF F hF N hN
  let e : CoordinateAlgebra k R ≃ₐ[k] R :=
    AlgEquiv.ofBijective (evaluation k R) ⟨he,evaluation_surjective k R r hg⟩
  let q : CoordinateAlgebra k R →ₐ[k] FrobeniusEnvelopingAlgebra.Coordinate k Q FQ :=
    FrobeniusEnvelopingQuotient.map F hF N hN
  have hpre (m : Carrier k R) : e.symm (m : R) =
      FrobeniusEnvelopingAlgebra.generator k _ F m := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (evaluation_generator k R m).symm
  let z : R →ₐ[k] FrobeniusEnvelopingAlgebra.Coordinate k Q FQ :=
    (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k R)
  have hc (x : Carrier k R) : (Bialgebra.counitAlgHom k R) (x : R) = 0 :=
    x.property.counit_eq_zero
  have hq : q.comp e.symm.toAlgHom = z := by
    apply AlgHom.ext_of_adjoin_eq_top hg
    rintro x ⟨j,rfl⟩
    change q (e.symm (r j : R)) = algebraMap k _ ((Bialgebra.counitAlgHom k R) (r j))
    rw [hpre,FrobeniusEnvelopingQuotient.map_generator]
    have hj : N.mkQ (r j) = 0 := by
      simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hr j
    rw [hj,map_zero,hc,map_zero]
  apply top_unique
  intro m _
  have hz := AlgHom.congr_fun hq (m : R)
  change q (e.symm (m : R)) = algebraMap k _ ((Bialgebra.counitAlgHom k R) m) at hz
  rw [hpre,FrobeniusEnvelopingQuotient.map_generator,hc,map_zero] at hz
  have hqm : N.mkQ m = 0 :=
    FrobeniusEnvelopingGeneratorInjection.generator_injective FQ
      (FrobeniusEnvelopingQuotient.quotientF_smul F hF N hN)
      (hz.trans (map_zero _).symm)
  simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hqm

include hg he in
/-- The same primitive coordinates generate the existing skew module. -/
theorem span_eq_top : Submodule.span (SkewPolynomial k) (Set.range r) = ⊤ := by
  let N := Submodule.span (SkewPolynomial k) (Set.range r)
  have h := stable_submodule_eq_top r hg he (scalarSubmodule N)
    (scalarSubmodule_frobenius N) (fun j => Submodule.subset_span ⟨j,rfl⟩)
  apply top_unique
  intro m _
  have hm : m ∈ scalarSubmodule N := by rw [h]; trivial
  exact hm

include hg he in
/-- Finiteness is derived over the noncommutative skew ring. -/
theorem finite [Finite J] : Module.Finite (SkewPolynomial k) (Carrier k R) := by
  apply Module.Finite.of_fg_top
  exact Submodule.fg_def.mpr ⟨Set.range r,Set.finite_range r,span_eq_top r hg he⟩

end LocalDensityMass.PrimitiveFrobeniusFiniteGeneration
