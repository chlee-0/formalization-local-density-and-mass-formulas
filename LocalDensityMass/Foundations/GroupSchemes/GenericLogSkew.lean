import LocalDensityMass.Foundations.FlatDescent.GenericNormTensorSquare
import LocalDensityMass.Geometry.Smoothening.OrthogonalDualNumberTangent

/-! Logarithmic Gram equation and skew MATRIX image.
dual coordinates and square-zero kernel;exterior membership is separate. -/
noncomputable section
open TrivSqZeroExt
open scoped Matrix TensorProduct
namespace LocalDensityMass.BasedLattice
section GramCancellation
variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
private theorem gram_cancel_skew (H : Matrix (Fin n) (Fin n) R)
    (hH : H.transpose = H)
    (hdet : (H.map (algebraMap R (FractionRing R))).det ≠ 0)
    (a : R) (X M : Matrix (Fin n) (Fin n) R)
    (hx : NaiveOrthogonal.identityGramDerivative H X = 0)
    (he : a • X = M * H) : M.transpose = -M := by
  have hs := congrArg (fun Y : Matrix (Fin n) (Fin n) R => a • Y)
    ((NaiveOrthogonal.identityGramDerivative_eq_zero_iff H X hH).mp hx)
  have hsk : (H * (a • X)).transpose = -(H * (a • X)) := by
    simpa only [Matrix.mul_smul, Matrix.transpose_smul, smul_neg] using hs
  rw [he] at hsk
  have hbal : H * M.transpose * H = H * (-M) * H := by
    calc
      H * M.transpose * H = (H * (M * H)).transpose := by
        simp only [Matrix.transpose_mul, hH, Matrix.mul_assoc]
      _ = -(H * (M * H)) := hsk
      _ = H * (-M) * H := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  let f := algebraMap R (FractionRing R)
  let HF := H.map f
  have hu : IsUnit HF.det := isUnit_iff_ne_zero.mpr hdet
  have hb := congrArg (fun Y : Matrix (Fin n) (Fin n) R => Y.map f) hbal
  simp only [Matrix.map_mul, Matrix.map_neg f (map_neg f)] at hb
  have hc := congrArg (fun Y : Matrix (Fin n) (Fin n) (FractionRing R) => HF⁻¹*Y*HF⁻¹) hb
  have hcancel (Y : Matrix (Fin n) (Fin n) (FractionRing R)) :
      HF⁻¹*(HF*Y*HF)*HF⁻¹ = Y := by
    calc
      _ = (HF⁻¹*HF)*Y*(HF*HF⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [Matrix.nonsing_inv_mul HF hu, Matrix.mul_nonsing_inv HF hu,
        Matrix.one_mul, Matrix.mul_one]
  change HF⁻¹*(HF*M.transpose.map f*HF)*HF⁻¹ =
    HF⁻¹*(HF*(-M.map f)*HF)*HF⁻¹ at hc
  have hm : M.transpose.map f = -(M.map f) := by
    simpa only [hcancel] using hc
  ext i j
  apply IsFractionRing.injective R (FractionRing R)
  change f (M j i) = f (-M i j)
  rw [map_neg]
  exact congrArg (fun Y : Matrix (Fin n) (Fin n) (FractionRing R) => Y i j) hm
end GramCancellation

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- Any OG(R) point has its source logarithmic Gram equation.
The derivation is the localized translated-point derivation. -/
theorem specialPoint_logGram (u : NaiveOrthogonal.Point L.gram Rₚ)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    NaiveOrthogonal.identityGramDerivative (L.gram.map (algebraMap A Rₚ))
      (u.inverse * u.matrix.map (L.specialTangentDerivation D m q ell)) = 0 := by
  let C := L.integralLocalizedDualCoordinates D m ell Rₚ
    (L.specialPrime D m q).primeCompl
  let d := L.specialTangentDerivation D m q ell
  have cf (r : Rₚ) : (C r).fst = r := AlgHom.congr_fun
    (L.integralLocalizedDualCoordinates_fst D m ell Rₚ
      (L.specialPrime D m q).primeCompl) r
  have cs (r : Rₚ) : (C r).snd = d r := rfl
  let e := NaiveOrthogonal.Point.map L.gram C u
  let c := NaiveOrthogonal.Point.map L.gram (inlAlgHom A Rₚ Rₚ) u⁻¹
  let v := c * e
  have hc : NaiveOrthogonal.Point.mapHom L.gram (fstHom A Rₚ Rₚ) c = u⁻¹ := by
    apply NaiveOrthogonal.Point.ext <;> ext i j <;> rfl
  have hd : NaiveOrthogonal.Point.mapHom L.gram (fstHom A Rₚ Rₚ) e = u := by
    apply NaiveOrthogonal.Point.ext
    · ext i j
      exact cf (u.matrix i j)
    · ext i j
      exact cf (u.inverse i j)
  have hv : v.matrix.map (fstHom A Rₚ Rₚ) = 1 := by
    change (NaiveOrthogonal.Point.mapHom L.gram (fstHom A Rₚ Rₚ) (c*e)).matrix = _
    rw [map_mul,hc,hd,inv_mul_cancel,NaiveOrthogonal.Point.one_matrix]
  let N := v.matrix - 1
  have hN : ∀ i j, N i j ∈ DualNumberTangent.ideal Rₚ := by
    have hn : N.map (fstHom A Rₚ Rₚ) = 0 := by
      rw [show N = v.matrix-1 from rfl,
        Matrix.map_sub _ (map_sub _),hv,Matrix.map_one _ (map_zero _) (map_one _),sub_self]
    intro i j
    exact congrArg (fun Y : Matrix (Fin n) (Fin n) Rₚ => Y i j) hn
  have hg : NaiveOrthogonal.identityGramDerivative
      (L.gram.map (algebraMap A (DualNumber Rₚ))) N = 0 := by
    apply (NaiveOrthogonal.squareZero_identity_gram_iff (DualNumberTangent.ideal Rₚ)
      (DualNumberTangent.ideal_square Rₚ) _ N hN).mp
    have hn : 1+N = v.matrix := by dsimp [N]; abel
    rw [hn]
    exact v.gram_eq
  have hvs : v.matrix.map snd = u.inverse * u.matrix.map d := by
    ext i j
    change (∑ k, inl (u.inverse i k) * C (u.matrix k j)).snd =
      ∑ k, u.inverse i k * d (u.matrix k j)
    rw [TrivSqZeroExt.snd_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [DualNumber.snd_mul,cs]
  have hNs : N.map snd = u.inverse * u.matrix.map d := by
    change (v.matrix-1).map snd = _
    rw [Matrix.map_sub snd (fun _ _ => rfl),hvs]
    have h1 : (1 : Matrix (Fin n) (Fin n) (DualNumber Rₚ)).map snd = 0 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply,h]
    rw [h1,sub_zero]
  rw [← hNs,← NaiveOrthogonal.dualGramDerivative_snd L.gram N,hg]
  rfl

/-- Tensor witness has a skew MATRIX image with zero ambient
coordinate diagonal. Tensor alternation/exterior membership is separate. -/
theorem specialWallMinimum_scaledLog_skewMatrix
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1)
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    let u := B.point LR (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm).ne_zero
    let d := L.specialTangentDerivation D m q ell
    ∃ t : Rₚ ⊗[A] ((L.normLattice D.uniformizer B.scale) ⊗[A]
        (L.normLattice D.uniformizer B.scale)),
      (algebraMap A Rₚ D.uniformizer)^B.scale • (u.inverse * u.matrix.map d) =
          L.specialNormTensorSquareMap D m q B.scale t * LR.gram ∧
      (L.specialNormTensorSquareMap D m q B.scale t).transpose =
          -(L.specialNormTensorSquareMap D m q B.scale t) ∧
      ∀ j, L.specialNormTensorSquareMap D m q B.scale t j j = 0 := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  letI : CharZero Rₚ := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective A Rₚ)
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ := L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  let u := B.point LR (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm).ne_zero
  let d := L.specialTangentDerivation D m q ell
  obtain ⟨t,ht⟩ := L.specialWallMinimum_scaledLog_tensor D m hm q hq g hg ell
  let M := L.specialNormTensorSquareMap D m q B.scale t
  let u0 := (L.receivingPointEquiv (E := FractionRing Rₚ)
    (FaithfulSMul.algebraMap_injective A Rₚ)).symm u
  have hx : NaiveOrthogonal.identityGramDerivative LR.gram
      (u.inverse*u.matrix.map d) = 0 :=
    L.specialPoint_logGram D m q u0 ell
  have hs : M.transpose = -M := gram_cancel_skew LR.gram
    LR.gram_symmetric.eq LR.generic_det_ne_zero _ _ M hx ht
  refine ⟨t,ht,hs,?_⟩
  intro j
  have hh := congrArg (fun Y : Matrix (Fin n) (Fin n) Rₚ => Y j j) hs
  have h2 : (2:Rₚ)*M j j = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hh
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
end LocalDensityMass.BasedLattice
