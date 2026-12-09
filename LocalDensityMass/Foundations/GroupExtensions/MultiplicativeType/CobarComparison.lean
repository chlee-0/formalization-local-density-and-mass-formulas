import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroComparison
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildMultiplicativeType
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildDiagonalizable
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildComplex

/-! The same adjoint coefficient occurs in B.2.6 and Remark B.2.4.
Only the parenthesization of its tensor cochains changes. -/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {K B V : Type u} [CommRing K] [CommRing B] [Bialgebra K B]
  [AddCommGroup V] [Module K V]

private abbrev assoc₂ : HochschildDescent.C2 K B V ≃ₗ[K] V ⊗[K] (B ⊗[K] B) :=
  TensorProduct.assoc K V B B

private abbrev assoc₃ :
    HochschildDescent.C3 K B V ≃ₗ[K] V ⊗[K] (B ⊗[K] (B ⊗[K] B)) :=
  (TensorProduct.assoc K (V ⊗[K] B) B B).trans (TensorProduct.assoc K V B (B ⊗[K] B))

theorem cobarD0_eq_descent (ρ : Comodule K B V) :
    cobarD0 ρ = @HochschildDescent.d0 K B V _ _ _ _ _ ρ := rfl

theorem cobarD1_assoc (ρ : Comodule K B V) (z : V ⊗[K] B) :
    letI := ρ
    assoc₂ (HochschildDescent.d1 z) = cobarD1 ρ z := by
  letI := ρ
  simp only [HochschildDescent.d1, cobarD1, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub, LinearMap.comp_apply, LinearEquiv.coe_coe,
    HochschildDescent.splitLast, LinearEquiv.apply_symm_apply]
  congr 1
  have h : assoc₂.toLinearMap ∘ₗ HochschildDescent.appendUnit K B (V ⊗[K] B) =
      (appendUnit K B B).lTensor V := TensorProduct.ext' (fun _ _ => rfl)
  exact LinearMap.congr_fun h z

private theorem cobar_assoc_coact (q : V ⊗[K] B) (b c : B) :
    assoc₃ ((q ⊗ₜ[K] b) ⊗ₜ[K] c) =
      TensorProduct.assoc K V B (B ⊗[K] B) (q ⊗ₜ[K] (b ⊗ₜ[K] c)) := by
  rw [LinearEquiv.trans_apply, TensorProduct.assoc_tmul]

private theorem cobar_assoc_first_split (v : V) (w : B ⊗[K] B) (c : B) :
    assoc₃ ((assoc₂.symm (v ⊗ₜ[K] w)) ⊗ₜ[K] c) =
      v ⊗ₜ[K] (TensorProduct.assoc K B B B (w ⊗ₜ[K] c)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b d => simp only [TensorProduct.assoc_symm_tmul, LinearEquiv.trans_apply,
      TensorProduct.assoc_tmul]
  | add w w' h h' => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, h, h']

private theorem cobar_assoc_second_split (v : V) (b : B) (w : B ⊗[K] B) :
    assoc₃ ((TensorProduct.assoc K (V ⊗[K] B) B B).symm
        ((v ⊗ₜ[K] b) ⊗ₜ[K] w)) = v ⊗ₜ[K] (b ⊗ₜ[K] w) := by
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, TensorProduct.assoc_tmul]

theorem cobarD2_assoc (ρ : Comodule K B V) (z : HochschildDescent.C2 K B V) :
    letI := ρ
    assoc₃ (HochschildDescent.d2 z) = cobarD2 ρ (assoc₂ z) := by
  letI := ρ
  change (assoc₃.toLinearMap ∘ₗ HochschildDescent.d2) z =
    (cobarD2 ρ ∘ₗ assoc₂.toLinearMap) z
  apply LinearMap.congr_fun
  apply TensorProduct.ext'
  intro q c
  induction q using TensorProduct.induction_on with
  | zero => simp
  | add q q' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
  | tmul v b =>
    letI cochainsOneGroup : AddCommGroup (HochschildDescent.C1 K B V) :=
      TensorProduct.addCommGroup (R := K) (M := V) (N := B)
    letI cochainsTwoGroup : AddCommGroup (HochschildDescent.C2 K B V) :=
      TensorProduct.addCommGroup (R := K) (M := HochschildDescent.C1 K B V) (N := B)
    letI cochainsThreeGroup : AddCommGroup (HochschildDescent.C3 K B V) :=
      TensorProduct.addCommGroup (R := K) (M := HochschildDescent.C2 K B V) (N := B)
    let q : HochschildDescent.C2 K B V := (v ⊗ₜ[K] b) ⊗ₜ[K] c
    let first : HochschildDescent.C1 K B V →ₗ[K] HochschildDescent.C2 K B V :=
      ρ.coact.rTensor B - HochschildDescent.splitLast K B V
    change assoc₃
      (first.rTensor B q + HochschildDescent.splitLast K B (HochschildDescent.C1 K B V) q -
        HochschildDescent.appendUnit K B (HochschildDescent.C2 K B V) q) = _
    simp only [first, q, LinearMap.rTensor_sub, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.sub_apply, LinearMap.rTensor_tmul, map_add, map_sub,
      HochschildDescent.splitLast, LinearMap.lTensor_tmul, HochschildDescent.appendUnit,
      TensorProduct.mk_apply, LinearMap.flip_apply, cobarD2, appendUnit,
      cobar_assoc_coact, cobar_assoc_first_split, cobar_assoc_second_split] <;> rfl

private theorem descentSplitExact : HochschildDescent.GroupAlgebraCobarExact.{u, u} := by
  intro A M W _ _ _ _ _
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact Hochschild.diagonalizable_oneCocycle_isCoboundary z hz
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (Hochschild.d1_comp_d0 (A := A) (B := MonoidAlgebra A M)
      (V := W)) y
  · exact Hochschild.diagonalizable_twoCocycle_isCoboundary z hz
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (Hochschild.d2_comp_d1 (A := A) (B := MonoidAlgebra A M)
      (V := W)) y

section Coefficients

variable {K B V : Type u} [CommRing K] [CommRing B] [HopfAlgebra K B]
  [AddCommGroup V] [Module K V]

private theorem coefficient_oneCoboundary
    (ρ : Comodule K B V) (hB : IsMultiplicativeType (CommHopfAlgCat.of K B))
    (z : V ⊗[K] B) (hz : cobarD1 ρ z = 0) : ∃ y, cobarD0 ρ y = z := by
  letI := ρ
  have hz' : HochschildDescent.d1 (A := K) (B := B) (V := V) z = 0 := by
    apply (assoc₂ (K := K) (B := B) (V := V)).injective
    rw [cobarD1_assoc (K := K) (B := B) (V := V) ρ, map_zero]
    exact hz
  obtain ⟨y, hy⟩ := HochschildDescent.multiplicativeType_oneCocycle_isCoboundary
    descentSplitExact (H := CommHopfAlgCat.of K B) (V := V) hB z hz'
  refine ⟨y, ?_⟩
  rw [cobarD0_eq_descent ρ]
  exact hy

private theorem coefficient_twoCoboundary
    (ρ : Comodule K B V) (hB : IsMultiplicativeType (CommHopfAlgCat.of K B))
    (z : V ⊗[K] (B ⊗[K] B)) (hz : cobarD2 ρ z = 0) : ∃ y, cobarD1 ρ y = z := by
  letI := ρ
  let e₂ := assoc₂ (K := K) (B := B) (V := V)
  let e₃ := assoc₃ (K := K) (B := B) (V := V)
  let z' := e₂.symm z
  have hz' : HochschildDescent.d2 (A := K) (B := B) (V := V) z' = 0 := by
    apply e₃.injective
    calc
      e₃ (HochschildDescent.d2 (A := K) (B := B) (V := V) z') = cobarD2 ρ (e₂ z') :=
        cobarD2_assoc (K := K) (B := B) (V := V) ρ z'
      _ = e₃ 0 := by rw [show e₂ z' = z from e₂.apply_symm_apply z, hz, map_zero]
  obtain ⟨y, hy⟩ := HochschildDescent.multiplicativeType_twoCocycle_isCoboundary
    descentSplitExact (H := CommHopfAlgCat.of K B) (V := V) hB z' hz'
  refine ⟨y, ?_⟩
  exact (cobarD1_assoc (K := K) (B := B) (V := V) ρ y).symm.trans
    ((congrArg e₂ hy).trans (e₂.apply_symm_apply z))

end Coefficients

variable {A R H : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing H] [HopfAlgebra A H] [Algebra.Smooth A R]

private abbrev fibreCoefficient {I : Ideal A} (f₀ : Fibre I R →ₐc[A ⧸ I] Fibre I H) :
    Comodule (A ⧸ I) (Fibre I H) (SquareZeroCoefficient I R) :=
  coefficientComodule (K := A ⧸ I) (R := Fibre I R) (B := Fibre I H) (J := I.Cotangent) f₀

set_option diagnostics true in
set_option maxHeartbeats 400000 in
/-- B.2.4 in the coefficient and tensor convention of the degree-one obstruction. -/
theorem squareZero_oneCoboundary {I : Ideal A} (f₀ : Fibre I R →ₐc[A ⧸ I] Fibre I H)
    (hH : IsMultiplicativeType (CommHopfAlgCat.of (A ⧸ I) (Fibre I H))) :
    ∀ z : SquareZeroCoefficient I R ⊗[A ⧸ I] Fibre I H,
      squareZeroD1 (A := A) (R := R) (B := H) I f₀ z = 0 →
        ∃ y, squareZeroD0 (A := A) (R := R) (B := H) I f₀ y = z := by
  let ρ := fibreCoefficient (I := I) (R := R) (H := H) f₀
  let vanishing := coefficient_oneCoboundary (K := A ⧸ I) (B := Fibre I H)
    (V := SquareZeroCoefficient I R) ρ hH
  exact vanishing

set_option diagnostics true in
set_option maxHeartbeats 400000 in
/-- B.2.4 in the coefficient and tensor convention of the degree-two obstruction. -/
theorem squareZero_twoCoboundary {I : Ideal A} (f₀ : Fibre I R →ₐc[A ⧸ I] Fibre I H)
    (hH : IsMultiplicativeType (CommHopfAlgCat.of (A ⧸ I) (Fibre I H))) :
    ∀ z : SquareZeroCoefficient I R ⊗[A ⧸ I] (Fibre I H ⊗[A ⧸ I] Fibre I H),
      squareZeroD2 (A := A) (R := R) (B := H) I f₀ z = 0 →
        ∃ y, squareZeroD1 (A := A) (R := R) (B := H) I f₀ y = z := by
  let ρ := fibreCoefficient (I := I) (R := R) (H := H) f₀
  let vanishing := coefficient_twoCoboundary (K := A ⧸ I) (B := Fibre I H)
    (V := SquareZeroCoefficient I R) ρ hH
  exact vanishing

end LocalDensityMass.Foundations.ConradB35
