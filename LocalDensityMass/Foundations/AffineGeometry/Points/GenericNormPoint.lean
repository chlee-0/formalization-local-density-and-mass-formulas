import LocalDensityMass.Foundations.LatticeTheory.GenericNormRange
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import LocalDensityMass.Geometry.WallForm.WallFactorization

noncomputable section
open IsLocalRing
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- The same natural point at the generic prime. -/
def specialPoint : NaiveOrthogonal.Point L.gram Rₚ :=
  NaiveOrthogonal.Point.map L.gram
    (IsScalarTower.toAlgHom A (L.geometricDilatationStage D m).carrier Rₚ)
    (L.universalPoint D m)

/-- Both arrays are the localization of the universal arrays. -/
theorem specialPoint_coordinates :
    (L.specialPoint D m q).matrix =
      (L.universalPoint D m).matrix.map
        (algebraMap (L.geometricDilatationStage D m).carrier Rₚ) ∧
    (L.specialPoint D m q).inverse =
      (L.universalPoint D m).inverse.map
        (algebraMap (L.geometricDilatationStage D m).carrier Rₚ) := ⟨rfl, rfl⟩

private theorem point_pairing
    (g : NaiveOrthogonal.Point L.gram Rₚ) (x y : Fin n → Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    (L.specialLattice D m hm q hq).h (g.matrix *ᵥ x) (g.matrix *ᵥ y) =
      (L.specialLattice D m hm q hq).h x y := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  change L.wallPairing Rₚ (g.matrix *ᵥ x) (g.matrix *ᵥ y) = L.wallPairing Rₚ x y
  have he := L.wallAutomorphism_preserves g x y
  change L.wallPairing Rₚ
    (Matrix.toLin (Pi.basisFun Rₚ (Fin n)) (Pi.basisFun Rₚ (Fin n)) g.matrix x)
    (Matrix.toLin (Pi.basisFun Rₚ (Fin n)) (Pi.basisFun Rₚ (Fin n)) g.matrix y) =
      L.wallPairing Rₚ x y at he
  simpa only [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] using he

private theorem point_norm_mem
    (g : NaiveOrthogonal.Point L.gram Rₚ) (i : ℕ) (x : Fin n → Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    x ∈ (L.specialLattice D m hm q hq).normLattice (algebraMap A Rₚ D.uniformizer) i →
      g.matrix *ᵥ x ∈ (L.specialLattice D m hm q hq).normLattice
        (algebraMap A Rₚ D.uniformizer) i := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  intro hx
  refine ⟨?_, ?_⟩
  · intro y
    have he := L.point_pairing D m hm q hq g x (g.inverse *ᵥ y)
    rw [Matrix.mulVec_mulVec, g.mul_inverse, Matrix.one_mulVec] at he
    rw [he]
    exact hx.1 (g.inverse *ᵥ y)
  · change 2 * (algebraMap A Rₚ D.uniformizer)^i ∣
      (L.specialLattice D m hm q hq).h (g.matrix *ᵥ x) (g.matrix *ᵥ x)
    rw [L.point_pairing D m hm q hq g x x]
    exact hx.2

include hm hq in
/-- Every OG(R) point,including both arrays,preserves the same
unsaturated B_i tensor image. It need not lift to a G(R) point. -/
theorem specialPoint_normTensor_mem_iff
    (g : NaiveOrthogonal.Point L.gram Rₚ) (i : ℕ) (x : Fin n → Rₚ) :
    (g.matrix *ᵥ x ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)) ↔
        x ∈ LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i))) ∧
    (g.inverse *ᵥ x ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)) ↔
        x ∈ LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i))) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  simp only [L.specialPrime_normRange D m hm q hq i]
  have hf : ∀ (p : NaiveOrthogonal.Point L.gram Rₚ) (y : Fin n → Rₚ),
      p.matrix *ᵥ y ∈ (L.specialLattice D m hm q hq).normLattice
        (algebraMap A Rₚ D.uniformizer) i ↔
      y ∈ (L.specialLattice D m hm q hq).normLattice
        (algebraMap A Rₚ D.uniformizer) i := by
    intro p y
    constructor
    · intro hy
      have hr := L.point_norm_mem D m hm q hq p⁻¹ i (p.matrix *ᵥ y) hy
      simpa only [NaiveOrthogonal.Point.inv_matrix, Matrix.mulVec_mulVec,
        p.inverse_mul, Matrix.one_mulVec] using hr
    · exact L.point_norm_mem D m hm q hq p i y
  exact ⟨hf g x, hf g⁻¹ x⟩
/-- The natural generic-stalk point has the ordered Wall
factorization and rank sum. All local hypotheses are derived properties. -/
theorem specialPoint_integralWallFactorization :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : CharZero Rₚ := charZero_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective A Rₚ)
    let LR := L.specialLattice D m hm q hq
    let g := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) (L.specialPoint D m q)
    ∃ l : List (NaiveOrthogonal.Point LR.gram Rₚ), l.prod = g ∧
      (∀ u ∈ l, LR.IsIntegralWallFactor (algebraMap A Rₚ D.uniformizer)
        (L.specialPrime_uniformizer D m q hq hm).ne_zero u) ∧
      (l.map LR.wallMovedRank).sum = LR.wallMovedRank g := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : CharZero Rₚ := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective A Rₚ)
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  exact (L.specialLattice D m hm q hq).exists_integralWallFactorization
    (algebraMap A Rₚ D.uniformizer) (L.specialPrime_uniformizer D m q hq hm)
      (L.receivingPointEquiv (E := FractionRing Rₚ)
        (FaithfulSMul.algebraMap_injective A Rₚ) (L.specialPoint D m q))
/-- The chosen minimum-block columns lie in the B_s
scalar tensor image, with no caller block or norm-membership certificate. -/
theorem specialWallMinimum_columns_normTensor
    (g : NaiveOrthogonal.Point L.gram Rₚ) (hg : g.matrix ≠ 1) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
    letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
    let LR := L.specialLattice D m hm q hq
    let gR := L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
    let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
      (L.specialPrime_uniformizer D m q hq hm) gR hg
    ∀ a : Fin B.rank,
      (fun j => LR.integralWallBlockZ gR B.W j a) ∈
        LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer B.scale)) ∧
      ∀ ell : AffineEtaleReduction.identityDifferential (A := A)
          (L.geometricDilatationStage D m).carrier →ₗ[A] A,
        (fun j => L.specialTangentDerivation D m q ell (LR.integralWallBlockZ gR B.W j a)) ∈
          LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer B.scale)) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  let LR := L.specialLattice D m hm q hq
  let gR : NaiveOrthogonal.Point LR.gram Rₚ :=
    L.receivingPointEquiv (E := FractionRing Rₚ)
      (FaithfulSMul.algebraMap_injective A Rₚ) g
  let B := LR.wallMinimumData (algebraMap A Rₚ D.uniformizer)
    (L.specialPrime_uniformizer D m q hq hm) gR hg
  change ∀ a : Fin B.rank,
    (fun j => LR.integralWallBlockZ gR B.W j a) ∈
      LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer B.scale)) ∧
    ∀ ell : AffineEtaleReduction.identityDifferential (A := A)
        (L.geometricDilatationStage D m).carrier →ₗ[A] A,
      (fun j => L.specialTangentDerivation D m q ell (LR.integralWallBlockZ gR B.W j a)) ∈
        LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer B.scale))
  intro a
  have hmem : (fun j => LR.integralWallBlockZ gR B.W j a) ∈
      LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer B.scale)) := by
    rw [L.specialPrime_normRange D m hm q hq B.scale]
    let v := LR.wallImage gR (fun j => B.W j a)
    have hform : LR.wallForm gR v v =
        (algebraMap A Rₚ D.uniformizer)^B.scale * B.E a a := by
      have hc : LR.integralWallBlockC gR B.W a a =
          (algebraMap A Rₚ D.uniformizer)^B.scale * B.E a a :=
        congrArg (fun C : Matrix (Fin B.rank) (Fin B.rank) Rₚ => C a a) B.block
      exact (LR.integralWallBlockC_wallForm gR B.W a a).symm.trans hc
    have hv := (LR.wallMinimum_line_norm (algebraMap A Rₚ D.uniformizer)
      gR B.scale B.minimum_scale v (B.E a a) hform).1
    have hz : v.val = (fun j => LR.integralWallBlockZ gR B.W j a) := by
      refine (LR.wallImage_val gR (fun j => B.W j a)).trans ?_
      ext j
      rfl
    simpa only [hz] using hv
  exact ⟨hmem, fun ell => L.specialTangentDerivation_normTensor_mem D m q ell
    B.scale (fun j => LR.integralWallBlockZ gR B.W j a) hmem⟩

end LocalDensityMass.BasedLattice
