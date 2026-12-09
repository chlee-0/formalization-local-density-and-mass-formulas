import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field

/-! In a finite étale algebra over a local ring with finite residue field of
characteristic two, the squares of an integral basis form another integral
basis. The proof uses the reduced residue tensor algebra and Nakayama;
it makes no assertion that Frobenius is invertible on A/2. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass.EtaleSquareBasis
variable {A O : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing O] [Nontrivial O] [Algebra A O]
    [Module.Finite A O] [Algebra.Etale A O]
    [Finite (ResidueField A)] [CharP (ResidueField A) 2]

omit [IsNoetherianRing A] in
/-- Squaring preserves the residue basis by injective étale Frobenius and
surjective Frobenius on the finite base residue field. -/
theorem residue_squares_independent {ι : Type*} (b : Basis ι A O) :
    LinearIndependent (ResidueField A)
      (fun j => (1 : ResidueField A) ⊗ₜ[A] (b j ^ 2)) := by
  let k := ResidueField A
  let R := k ⊗[A] O
  letI : Nontrivial R := (not_subsingleton_iff_nontrivial).mp (fun hs =>
    not_subsingleton O ((IsLocalRing.subsingleton_tensorProduct (R := A) (M := O)).mp hs))
  letI : CharP R 2 := charP_of_injective_algebraMap (algebraMap k R).injective 2
  letI : Algebra.FormallyUnramified k R := inferInstance
  letI : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field k R
  have h := (b.baseChange k).linearIndependent.map_of_surjective_injective
    (frobenius k 2) (frobenius R 2).toAddMonoidHom
    (surjective_frobenius k 2)
    (fun x hx => (frobenius_inj R 2) (hx.trans (map_zero _).symm))
    (fun a x => by
      change (frobenius R 2) (a • x) = (frobenius k 2) a • (frobenius R 2) x
      rw [_root_.frobenius_def, _root_.frobenius_def, _root_.frobenius_def,
        Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow])
  have he : (frobenius R 2).toAddMonoidHom ∘ (b.baseChange k) =
      fun j => (1 : k) ⊗ₜ[A] (b j ^ 2) := by
    funext j
    simp only [Function.comp_apply, Basis.baseChange_apply]
    change (frobenius R 2) ((1 : k) ⊗ₜ[A] b j) = _
    rw [_root_.frobenius_def, Algebra.TensorProduct.tmul_pow, one_pow]
  rw [he] at h
  exact h

/-- Basis lifting gives an integral basis consisting of the same squares. -/
theorem exists_square_basis {ι : Type*} [Fintype ι] (b : Basis ι A O) :
    ∃ c : Basis ι A O, ∀ j, c j = b j ^ 2 := by
  letI : Module.FinitePresentation A O := Module.finitePresentation_of_finite A O
  have hli := residue_squares_independent b
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by
    exact (Module.finrank_eq_card_basis (b.baseChange (ResidueField A))).symm)
  apply Module.exists_basis_of_basis_baseChange (fun j => b j ^ 2)
  · exact hli
  · exact hsp
  · apply Module.Flat.rTensor_preserves_injective_linearMap
    exact Subtype.val_injective

/-- The constructed basis retains the exact integral square values. -/
def squareBasis {ι : Type*} [Fintype ι] (b : Basis ι A O) : Basis ι A O :=
  Classical.choose (exists_square_basis b)

@[simp] theorem squareBasis_apply {ι : Type*} [Fintype ι] (b : Basis ι A O) (j : ι) :
    squareBasis b j = b j ^ 2 := Classical.choose_spec (exists_square_basis b) j
end LocalDensityMass.EtaleSquareBasis
