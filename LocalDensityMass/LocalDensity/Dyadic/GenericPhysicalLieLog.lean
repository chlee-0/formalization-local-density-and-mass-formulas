import LocalDensityMass.Geometry.WallForm.GenericPhysicalWallLog
import LocalDensityMass.LocalDensity.Dyadic.GenericPhysicalLieConjugationRange

/-! Logarithm at all points of the physical image. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
section MatrixCalculus
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
-- The scaled-log Leibniz theorem is private; this comparison
-- retains its matrix/derivation statement.
private theorem physicalLog_derivMatrix_mul (d : Derivation A R R) {n j k : ℕ}
    (X : Matrix (Fin n) (Fin j) R) (Y : Matrix (Fin j) (Fin k) R) :
    (X*Y).map d = X.map d*Y+X*Y.map d := by
  ext i b
  change d (∑ a, X i a*Y a b) =
    (∑ a, d (X i a)*Y a b)+∑ a, X i a*d (Y a b)
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [d.leibniz]
  simp only [smul_eq_mul]
  ring
private theorem physicalLog_derivMatrix_one (d : Derivation A R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map d = 0 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.map_apply,Matrix.one_apply_eq,d.map_one_eq_zero,Matrix.zero_apply]
  · simp only [Matrix.map_apply,Matrix.one_apply_ne h,map_zero,Matrix.zero_apply]
private theorem physicalLog_product (d : Derivation A R R) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) A) (u v : NaiveOrthogonal.Point H R) :
    (u*v).inverse*(u*v).matrix.map d =
      v.inverse*(u.inverse*u.matrix.map d)*v.matrix+v.inverse*v.matrix.map d := by
  change (v.inverse*u.inverse)*(u.matrix*v.matrix).map d = _
  rw [physicalLog_derivMatrix_mul,Matrix.mul_add]
  calc
    _ = v.inverse*(u.inverse*u.matrix.map d)*v.matrix+
        v.inverse*(u.inverse*u.matrix)*v.matrix.map d := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [u.inverse_mul,Matrix.mul_one]
end MatrixCalculus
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

/-- Every point logarithm belongs to the physical image,
by same minimum Wall factor and its strict moved-rank decrease. -/
theorem specialPoint_log_mem_physicalLieTensorRange
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A)
    (g : NaiveOrthogonal.Point L.gram Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    let d := L.specialTangentDerivation D m q ell
    (g.inverse*g.matrix.map d).map (algebraMap Rₚ (FractionRing Rₚ)) ∈
      LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  letI : CharZero Rₚ := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective A Rₚ)
  let K := FractionRing Rₚ
  let f := algebraMap Rₚ K
  let LR := L.specialLattice D m hm q hq
  let e : NaiveOrthogonal.Point L.gram Rₚ ≃* NaiveOrthogonal.Point LR.gram Rₚ :=
    L.receivingPointEquiv (E := K) (FaithfulSMul.algebraMap_injective A Rₚ)
  let d := L.specialTangentDerivation D m q ell
  let logK (g : NaiveOrthogonal.Point L.gram Rₚ) :=
    (g.inverse*g.matrix.map d).map f
  let I := LinearMap.range (L.specialPhysicalLieTensorMap D m hm q hq)
  let rnk (g : NaiveOrthogonal.Point L.gram Rₚ) := (1-g.matrix.map f).rank
  have hall : ∀ r, ∀ g : NaiveOrthogonal.Point L.gram Rₚ, rnk g=r → logK g ∈ I := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro g hr
      by_cases hg : g.matrix=1
      · change (g.inverse*g.matrix.map d).map f ∈ I
        rw [hg,physicalLog_derivMatrix_one,Matrix.mul_zero]
        have hz : (0 : Matrix (Fin n) (Fin n) Rₚ).map f = 0 := by
          ext i j
          exact map_zero f
        rw [hz]
        exact I.zero_mem
      · let gR : NaiveOrthogonal.Point LR.gram Rₚ := e g
        let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
          (L.specialPrime_uniformizer D m q hq hm) gR hg
        let u := B.point LR (algebraMap A Rₚ D.uniformizer)
          (L.specialPrime_uniformizer D m q hq hm).ne_zero
        let u0 : NaiveOrthogonal.Point L.gram Rₚ := e.symm u
        let g' := u0⁻¹*g
        have hlt : rnk g'<r := by
          rw [← hr]
          change (1-(u.inverse*g.matrix).map f).rank<(1-g.matrix.map f).rank
          rw [Matrix.map_mul]
          exact B.rank_lt LR (algebraMap A Rₚ D.uniformizer)
            (L.specialPrime_uniformizer D m q hq hm).ne_zero
        have hrest : logK g' ∈ I := ih (rnk g') hlt g' rfl
        have hu : logK u0 ∈ I := by
          obtain ⟨t,ht⟩ := L.specialWallMinimum_log_mem_physicalLieTensorRange
            D m hm q hq g hg ell
          exact ⟨t,ht⟩
        have hc := L.specialPoint_conjugate_physicalLieTensorRange
          D m hm q hq g' (logK u0) hu
        have heq : logK (u0*g') =
            (g'.inverse.map f)*logK u0*(g'.matrix.map f)+logK g' := by
          let fm : Matrix (Fin n) (Fin n) Rₚ →ₐ[Rₚ] Matrix (Fin n) (Fin n) K :=
            (Algebra.ofId Rₚ K).mapMatrix
          have hlog (v : NaiveOrthogonal.Point L.gram Rₚ) :
              fm (v.inverse*v.matrix.map d) = logK v := rfl
          have he := congrArg fm (physicalLog_product d L.gram u0 g')
          rw [hlog,map_add,
            map_mul fm (g'.inverse*(u0.inverse*u0.matrix.map d)) g'.matrix,
            map_mul fm g'.inverse (u0.inverse*u0.matrix.map d),hlog,hlog] at he
          exact he
        have hprod : u0*g'=g := by dsimp only [g']; exact mul_inv_cancel_left u0 g
        rw [hprod] at heq
        rw [heq]
        exact I.add_mem hc hrest
  exact hall (rnk g) g rfl
end LocalDensityMass.BasedLattice
