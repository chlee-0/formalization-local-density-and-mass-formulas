import LocalDensityMass.Foundations.HopfAlgebras.CoactionInvariantDescent

/-! Exact quotient coactions and their scalar-point representations.
The base-field invariant is constructed in the whole quotient. -/
noncomputable section
open TensorProduct
open scoped TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  (δ : V →ₗ[k] V ⊗[k] R) (S : Submodule k V)

/-- Whole coaction stability, retaining the exact quotient. -/
def Stable : Prop := S ≤ LinearMap.ker ((TensorProduct.map S.mkQ LinearMap.id).comp δ)

/-- Quotient of the displayed coaction, constructed from whole stability. -/
def quotient (hS : Stable δ S) : V ⧸ S →ₗ[k] (V ⧸ S) ⊗[k] R :=
  S.liftQ ((TensorProduct.map S.mkQ LinearMap.id).comp δ) hS

@[simp] theorem quotient_mkQ (hS : Stable δ S) (v : V) :
    quotient δ S hS (S.mkQ v) = TensorProduct.map S.mkQ LinearMap.id (δ v) := rfl

variable {K : Type u} [Field K] [Algebra k K]

/-- All quotient coaction coefficients have exactly the point values. -/
theorem evaluate_quotient_map (p : R →ₐ[k] K) (w : V ⊗[k] R) :
    evaluate p (TensorProduct.map S.mkQ LinearMap.id w) =
      AlgebraTensorModule.lTensor K K S.mkQ (evaluate p w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r => simp [evaluate]

/-- Whole scalar quotient map intertwines the point operators. -/
theorem operator_quotient (hS : Stable δ S) (p : R →ₐ[k] K) (z : K ⊗[k] V) :
    operator (quotient δ S hS) p (AlgebraTensorModule.lTensor K K S.mkQ z) =
      AlgebraTensorModule.lTensor K K S.mkQ (operator δ p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    simp only [AlgebraTensorModule.lTensor_tmul,operator,LinearMap.liftBaseChange_tmul,
      LinearMap.comp_apply,quotient_mkQ,evaluate_quotient_map,map_smul]

variable {G : Type u} [Group G] (ρ : G →* Module.End K (K ⊗[k] V))
  (points : G → (R →ₐ[k] K))
  (hρ : ∀ g, ρ g = operator δ (points g))

/-- Surjectivity of the whole scalar quotient, with no chosen finite basis. -/
theorem scalarQuotient_surjective :
    Function.Surjective (AlgebraTensorModule.lTensor K K S.mkQ) :=
  LinearMap.lTensor_surjective K S.mkQ_surjective

/-- Exact quotient point representation; group laws are reflected through the
surjective tensor quotient, not supplied as a quotient certificate. -/
def quotientRepresentation (hS : Stable δ S) : G →* Module.End K (K ⊗[k] (V ⧸ S)) where
  toFun g := operator (quotient δ S hS) (points g)
  map_one' := by
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := scalarQuotient_surjective S w
    rw [operator_quotient,← hρ,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := scalarQuotient_surjective S w
    change operator (quotient δ S hS) (points (g*h)) _ =
      operator (quotient δ S hS) (points g) (operator (quotient δ S hS) (points h) _)
    rw [operator_quotient,operator_quotient,operator_quotient,← hρ,← hρ,← hρ,map_mul]
    rfl

/-- Nonzero base-field quotient invariants lift outside S, preserving
all coaction coefficients modulo the exact subspace. -/
theorem lift_quotient_invariant (hS : Stable δ S)
    (h : ∃ z : V ⧸ S, z ≠ 0 ∧ quotient δ S hS z = z ⊗ₜ[k] (1 : R)) :
    ∃ v : V, v ∉ S ∧ TensorProduct.map S.mkQ LinearMap.id (defect δ v) = 0 := by
  obtain ⟨z,hz,hδ⟩ := h
  obtain ⟨v,rfl⟩ := S.mkQ_surjective z
  refine ⟨v,fun hv => hz ((Submodule.Quotient.mk_eq_zero S).mpr hv),?_⟩
  change TensorProduct.map S.mkQ LinearMap.id (δ v-v ⊗ₜ[k] (1 : R)) = 0
  rw [map_sub,← quotient_mkQ δ S hS,hδ]
  simp
end LocalDensityMass.CoactionInvariants
