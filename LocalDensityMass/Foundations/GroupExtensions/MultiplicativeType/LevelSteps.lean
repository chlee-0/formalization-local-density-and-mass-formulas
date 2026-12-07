import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicPointLimit
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroSteps
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.FibreTower
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.StageConjugation
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MultiplicativeBaseChange

/-! The two infinitesimal steps in B.3.5 on the square-zero ideal
`J^(n+1)/J^(n+2)` of the upper quotient. -/

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R B : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [Algebra.Smooth A R] (J : Ideal A)

private theorem transition_surjective (n : ℕ) : Function.Surjective (transition J n) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

abbrev AdjacentIdeal (n : ℕ) := scalarKernel (transition J n)

def LevelKernelCobarComparisons : Prop :=
  ∀ n (f₀ : ScalarStage (R := R) (B := B) J n),
    Nonempty (KernelCobarComparison (AdjacentIdeal J n)
      (prescribedFibreHom (transition J n) (transition_surjective J n) f₀))

private theorem adjacentFibre_multiplicativeType (n : ℕ)
    (hB : IsMultiplicativeType (CommHopfAlgCat.of A B)) :
    IsMultiplicativeType (CommHopfAlgCat.of (Level J (n + 1) ⧸ (AdjacentIdeal J n))
      (Fibre (AdjacentIdeal J n) (Level J (n + 1) ⊗[A] B))) :=
  isMultiplicativeType_of_iso (CommHopfAlgCat.isoMk (fibreTowerEquiv (A := A) (AdjacentIdeal J n) B))
    (isMultiplicativeType_baseChange hB)

/-- The map on adjacent levels is onto, by the vanishing of the obstruction in degree two. -/
theorem scalarStep_surjective
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := B) J)
    (hB : IsMultiplicativeType (CommHopfAlgCat.of A B)) (n : ℕ) :
    Function.Surjective (scalarStep (R := R) (B := B) J n) := by
  intro f₀
  obtain ⟨comparison⟩ := comparison_of_upstream n f₀
  obtain ⟨f, hf⟩ := squareZero_scalarHom_lift (transition_ker_square_zero J n)
    (adjacentFibre_multiplicativeType J n hB) comparison
  exact ⟨f, (prescribedFibreHom_eq_iff (transition J n) (transition_surjective J n) f f₀).mp hf⟩

private theorem stepPoint_kernel_of_fibreKernel (n : ℕ)
    (s : FibreKernel (AdjacentIdeal J n) (Level J (n + 1) ⊗[A] R) (Level J (n + 1))) :
    stepPoint J n
      ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := Level J (n + 1))
        (A := R) (R := Level J (n + 1))).symm s.val) = 1 := by
  let S := Level J (n + 1)
  let I := AdjacentIdeal J n
  let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := S) (A := R) (R := S)
  let q := (Algebra.TensorProduct.rid S S (S ⧸ I)).toAlgHom
  have hq : q.comp (reduceAlg I) = Ideal.Quotient.mkₐ S I := by
    apply AlgHom.ext
    intro x
    change (Algebra.TensorProduct.rid S S (S ⧸ I)) (1 ⊗ₜ[S] x) = _
    simp [Algebra.smul_def]
  have hs : AlgHom.mapValue (Ideal.Quotient.mkₐ S I) s.val = 1 := by
    rw [← hq, AlgHom.mapValue_comp, MonoidHom.comp_apply]
    change AlgHom.mapValue q (AlgHom.mapValue (reduceAlg I) s.val) = 1
    rw [show AlgHom.mapValue (reduceAlg I) s.val = 1 from s.property, map_one]
  let v := quotientScalarEquiv (transition J n) (transition_surjective J n)
  apply ofConv_injective
  apply AlgHom.ext
  intro r
  let t : S ⊗[A] R := (1 : S) ⊗ₜ[A] r
  have h := congrArg (fun p : Points S (S ⊗[A] R) (S ⧸ I) => v (p.ofConv t)) hs
  change v (Ideal.Quotient.mk I (s.val.ofConv t)) =
    v (Ideal.Quotient.mk I (Coalgebra.counit (R := S) t)) at h
  change transition J n ((e.symm s.val).ofConv r) =
    (algebraMap A (Level J n)) (Coalgebra.counit (R := A) r)
  rw [TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply]
  have hv x : v (Ideal.Quotient.mk I x) = transition J n x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk (transition_surjective J n) x
  have hε : Coalgebra.counit (R := S) t = algebraMap A S (Coalgebra.counit (R := A) r) :=
    AlgHom.congr_fun (Bialgebra.counitAlgHom_comp_includeRight (R := A) (A := S) (B := R)) r
  simp only [hv, hε, AlgHom.commutes] at h
  exact h

/-- Each fibre is a single orbit of the kernel of the adjacent point reduction. -/
theorem scalarStep_transitive
    (comparison_of_upstream : LevelKernelCobarComparisons (R := R) (B := B) J)
    (hB : IsMultiplicativeType (CommHopfAlgCat.of A B)) (n : ℕ)
    (f g : ScalarStage (R := R) (B := B) J (n + 1)) (h : scalarStep J n f = scalarStep J n g) :
    ∃ c : Point A R (Level J (n + 1)), stepPoint J n c = 1 ∧ conjugateScalarHom c f = g := by
  let f₀ := scalarStep J n f
  obtain ⟨comparison⟩ := comparison_of_upstream n f₀
  have hf := (prescribedFibreHom_eq_iff (transition J n) (transition_surjective J n) f f₀).mpr rfl
  have hg := (prescribedFibreHom_eq_iff (transition J n) (transition_surjective J n) g f₀).mpr h.symm
  obtain ⟨s, hs⟩ := squareZero_scalarHom_conjugate
    (transition_ker_square_zero J n) (adjacentFibre_multiplicativeType J n hB) comparison f g hf hg
  let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := A) (K := Level J (n + 1))
    (A := R) (R := Level J (n + 1))
  refine ⟨e.symm s.val, stepPoint_kernel_of_fibreKernel J n s, ?_⟩
  apply BialgHom.coe_toAlgHom_injective
  apply toConv_injective
  rw [conjugateScalarHom, e.apply_symm_apply, conjugateHopf_toAlgHom]
  exact hs.symm

end LocalDensityMass.Foundations.ConradB35
