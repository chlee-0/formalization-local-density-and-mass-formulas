import LocalDensityMass.Foundations.GroupSchemes.GenericLogSkew
import LocalDensityMass.Invariants.CanonicalSubmoduleBasisMatrixBasic

/-! Tensor coordinates of the norm lattices B_i. -/
noncomputable section
open Module
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem norm_basis_exists (i : ℕ) :
    Nonempty (Basis (Fin n) A (L.normLattice D.uniformizer i)) := by
  classical
  obtain ⟨v,hv⟩ := L.normLattice_eq_canonical_basis D i
  let c : Fin n → A := fun a =>
    if a.val = 0 then D.uniformizer^((D.ramificationIndex+i-
      min (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i)
        (D.ramificationIndex+i)+1)/2)
    else if a.val = 1 then D.uniformizer^((D.ramificationIndex+i-
      min (L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i)
        (D.ramificationIndex+i)+1)/2)
    else 1
  have hc (a : Fin n) : c a ≠ 0 := by
    dsimp only [c]
    split_ifs <;> first
    | exact pow_ne_zero _ D.uniformizer_irreducible.ne_zero
    | exact one_ne_zero
  have hi : LinearIndependent A (fun a => (v a : Fin n → A)) :=
    v.linearIndependent.map' (L.pairingLattice D.uniformizer i).subtype
      (Submodule.ker_subtype _)
  have hs : LinearIndependent A (fun a => c a • (v a : Fin n → A)) := by
    rw [linearIndependent_iff'] at hi ⊢
    intro s g h a ha
    have ht : ∑ j ∈ s, (g j*c j) • (v j : Fin n → A) = 0 := by
      simpa only [mul_smul] using h
    exact (mul_eq_zero.mp (hi s (fun j => g j*c j) ht a ha)).resolve_right (hc a)
  have he : Submodule.span A (Set.range (fun a => c a • (v a : Fin n → A))) =
      L.normLattice D.uniformizer i := hv.symm
  exact ⟨(Basis.span hs).map (LinearEquiv.ofEq _ _ he)⟩

/-- An internally chosen basis of the same integral B_i. -/
def normBasis (i : ℕ) : Basis (Fin n) A (L.normLattice D.uniformizer i) :=
  Classical.choice (L.norm_basis_exists D i)

variable (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- B_i tensor-square basis, then left R base change. -/
def specialNormTensorCoordinates (i : ℕ) :
    Rₚ ⊗[A] ((L.normLattice D.uniformizer i) ⊗[A]
      (L.normLattice D.uniformizer i)) ≃ₗ[Rₚ] (Fin n × Fin n → Rₚ) :=
  (((L.normBasis D i).tensorProduct
    (L.normBasis D i)).baseChange Rₚ).equivFun

private theorem normTensorSquareMap_eq_basis_mul_transpose (i : ℕ)
    (t : Rₚ ⊗[A] ((L.normLattice D.uniformizer i) ⊗[A]
      (L.normLattice D.uniformizer i))) :
    let b := L.normBasis D i
    let W := (L.submoduleBasisMatrix (L.normLattice D.uniformizer i) b).map
      (algebraMap A Rₚ)
    let C : Matrix (Fin n) (Fin n) Rₚ := fun j k =>
      L.specialNormTensorCoordinates D m q i t (j,k)
    L.specialNormTensorSquareMap D m q i t = W*C*W.transpose := by
  dsimp only
  classical
  let b := L.normBasis D i
  let bt := (b.tensorProduct b).baseChange Rₚ
  let W := (L.submoduleBasisMatrix (L.normLattice D.uniformizer i) b).map
    (algebraMap A Rₚ)
  have ht := bt.sum_repr t
  conv_lhs => rw [← ht]
  simp only [map_sum, map_smul]
  ext j k
  simp only [Basis.baseChange_apply, Basis.tensorProduct_apply',
    L.specialNormTensorSquareMap_tmul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, specialNormTensorCoordinates, Basis.equivFun_apply,
    W, submoduleBasisMatrix, Matrix.map_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ x : Fin n, (bt.repr t) (x,a) *
      L.specialNormTensorSquareMap D m q i (bt (x,a)) j k) =
    (∑ x : Fin n, algebraMap A Rₚ ((b x).val j) * (bt.repr t) (x,a)) *
      algebraMap A Rₚ ((b a).val k)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have hb : bt (d,a) = (1:Rₚ) ⊗ₜ[A] (b d ⊗ₜ[A] b a) := by
    simp only [bt, Basis.baseChange_apply, Basis.tensorProduct_apply]
  rw [hb,L.specialNormTensorSquareMap_tmul]
  ring

private theorem basis_sandwich_injective
    {R : Type*} [CommRing R] [IsDomain R]
    (W : Matrix (Fin n) (Fin n) R)
    (hdet : (W.map (algebraMap R (FractionRing R))).det ≠ 0) :
    Function.Injective (fun C : Matrix (Fin n) (Fin n) R => W*C*W.transpose) := by
  let f := algebraMap R (FractionRing R)
  let WF := W.map f
  have hu : IsUnit WF.det := isUnit_iff_ne_zero.mpr hdet
  have hut : IsUnit WF.transpose.det := by rw [Matrix.det_transpose]; exact hu
  have hc (C : Matrix (Fin n) (Fin n) (FractionRing R)) :
      WF⁻¹*(WF*C*WF.transpose)*WF.transpose⁻¹ = C := by
    calc
      _ = (WF⁻¹*WF)*C*(WF.transpose*WF.transpose⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = C := by rw [Matrix.nonsing_inv_mul WF hu,
        Matrix.mul_nonsing_inv WF.transpose hut,Matrix.one_mul,Matrix.mul_one]
  intro C E he
  have hf := congrArg (fun Y : Matrix (Fin n) (Fin n) R => Y.map f) he
  simp only [Matrix.map_mul] at hf
  change WF*C.map f*WF.transpose = WF*E.map f*WF.transpose at hf
  have h := congrArg (fun Y : Matrix (Fin n) (Fin n) (FractionRing R) =>
    WF⁻¹*Y*WF.transpose⁻¹) hf
  change WF⁻¹*(WF*C.map f*WF.transpose)*WF.transpose⁻¹ =
    WF⁻¹*(WF*E.map f*WF.transpose)*WF.transpose⁻¹ at h
  simp only [hc] at h
  ext i j
  apply IsFractionRing.injective R (FractionRing R)
  exact congrArg (fun Y : Matrix (Fin n) (Fin n) (FractionRing R) => Y i j) h

include hm hq in
private theorem norm_sandwich_injective (i : ℕ) :
    Function.Injective (fun C : Matrix (Fin n) (Fin n) Rₚ =>
      ((L.submoduleBasisMatrix (L.normLattice D.uniformizer i)
        (L.normBasis D i)).map (algebraMap A Rₚ))*C*
      ((L.submoduleBasisMatrix (L.normLattice D.uniformizer i)
        (L.normBasis D i)).map (algebraMap A Rₚ)).transpose) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  apply basis_sandwich_injective
  let W := L.submoduleBasisMatrix (L.normLattice D.uniformizer i)
    (L.normBasis D i)
  have hdR : algebraMap A Rₚ W.det = (W.map (algebraMap A Rₚ)).det := by
    simpa only [RingHom.mapMatrix_apply] using (algebraMap A Rₚ).map_det W
  have hdF : algebraMap Rₚ (FractionRing Rₚ) (W.map (algebraMap A Rₚ)).det =
      ((W.map (algebraMap A Rₚ)).map (algebraMap Rₚ (FractionRing Rₚ))).det := by
    simpa only [RingHom.mapMatrix_apply] using
      (algebraMap Rₚ (FractionRing Rₚ)).map_det (W.map (algebraMap A Rₚ))
  rw [← hdF,← hdR]
  intro hz
  have hr := (IsFractionRing.injective Rₚ (FractionRing Rₚ))
    (hz.trans (map_zero _).symm)
  have ha := (FaithfulSMul.algebraMap_injective A Rₚ)
    (hr.trans (map_zero _).symm)
  exact L.submoduleBasisMatrix_det_ne_zero (L.normLattice D.uniformizer i)
    (L.normBasis D i) ha

include hm hq in
/-- Faithful literal tensor inclusion, without saturation or an inverse Gram in R. -/
theorem specialNormTensorSquareMap_injective (i : ℕ) :
    Function.Injective (L.specialNormTensorSquareMap D m q i) := by
  intro t u he
  rw [L.normTensorSquareMap_eq_basis_mul_transpose D m q i t,L.normTensorSquareMap_eq_basis_mul_transpose D m q i u] at he
  have hc := L.norm_sandwich_injective D m hm q hq i he
  apply (L.specialNormTensorCoordinates D m q i).injective
  funext p
  exact congrArg (fun C : Matrix (Fin n) (Fin n) Rₚ => C p.1 p.2) hc

/-- Scaled logarithmic tensor is alternating in the same B_s basis.
Matrix skewness is transported through a proved faithful integral coefficient map. -/
theorem specialWallMinimum_scaledLog_skewTensor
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
      let C : Matrix (Fin n) (Fin n) Rₚ := fun j k =>
        L.specialNormTensorCoordinates D m q B.scale t (j,k)
      C.transpose = -C ∧ ∀ j, C j j = 0 := by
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
  obtain ⟨t,ht,hM,_⟩ :=
    L.specialWallMinimum_scaledLog_skewMatrix D m hm q hq g hg ell
  let b := L.normBasis D B.scale
  let W := (L.submoduleBasisMatrix (L.normLattice D.uniformizer B.scale) b).map
    (algebraMap A Rₚ)
  let C : Matrix (Fin n) (Fin n) Rₚ := fun j k =>
    L.specialNormTensorCoordinates D m q B.scale t (j,k)
  have he : L.specialNormTensorSquareMap D m q B.scale t = W*C*W.transpose :=
    L.normTensorSquareMap_eq_basis_mul_transpose D m q B.scale t
  have hs : W*C.transpose*W.transpose = W*(-C)*W.transpose := by
    calc
      W*C.transpose*W.transpose = (W*C*W.transpose).transpose := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
      _ = -(W*C*W.transpose) := by rw [← he]; exact hM
      _ = W*(-C)*W.transpose := by rw [Matrix.mul_neg,Matrix.neg_mul]
  have hc : C.transpose = -C :=
    L.norm_sandwich_injective D m hm q hq B.scale hs
  refine ⟨t,ht,hc,?_⟩
  intro j
  have hh := congrArg (fun Y : Matrix (Fin n) (Fin n) Rₚ => Y j j) hc
  have h2 : (2:Rₚ)*C j j = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hh
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

-- Exterior/rho/J_L, both Lie inclusions, physical tensor and density remain open.
end LocalDensityMass.BasedLattice
