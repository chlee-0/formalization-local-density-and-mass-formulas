import LocalDensityMass.Geometry.Residual.LinearAlgebraCyclicResidualPair
import LocalDensityMass.Foundations.FiniteGroups.LinearAlgebraCyclicPairMinimum
import LocalDensityMass.Geometry.Residual.CyclicResidualPair

/-! Odd-prime exclusion through a nonzero quotient eigenclass
and the entire full residual kernel action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction PolynomialCyclicSplit
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance primeExclusionSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
local instance primeExclusionReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
variable (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O]
variable {E : Type u} [CommRing E] [Algebra κ E]

/-- The full residual action retains the rho-eigenvalue on
every norm tensor eigenvector. -/
theorem cyclicResidueClass_eigen
    (ρ : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra; O →ₐ[A] E)
    (s : ℕ) (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (c : O) (b : O ⊗[A] L.normLattice D.uniformizer s)
    (hb : L.cyclicOperator D m O g (L.tensorNormInclusion D.uniformizer s b) =
      c • L.tensorNormInclusion D.uniformizer s b) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra O E := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    letI := L.residualModule D s
    L.changedResidualTensorEquiv D (T := E) s (L.smoothMatrixPoints D m O g)
      (L.cyclicResidueClass D ρ s b) = ρ c • L.cyclicResidueClass D ρ s b := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra O E := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  letI := L.residualModule D s
  rw [cyclicResidueClass, L.changedResidualTensorEquiv_projection]
  change L.residueTensorProjection D s
    (TensorActionScalarChange.action (L.smoothPointNormTensorEquiv D s
      (L.smoothMatrixPoints D m O g)) (ScalarExtension.map ρ b)) = _
  have hmap := TensorActionScalarChange.action_map (A := A) (S := O) (T := E)
    (L.smoothPointNormTensorEquiv D s (L.smoothMatrixPoints D m O g)) b
  change TensorActionScalarChange.action _ (ScalarExtension.map ρ b) =
    ScalarExtension.map ρ (L.smoothPointNormTensorEquiv D s (L.smoothMatrixPoints D m O g) b) at hmap
  rw [hmap, L.cyclicNorm_eigen D m O s g c b hb, ScalarExtension.map_smul, map_smul]

/-- Any odd cyclic lift of a U point contradicts its full
residual unit action. All eigenclasses and polar values are constructed here. -/
theorem reducedKernelLift_oddPrime_false [IsDomain O] [IsLocalRing O]
    [Module.Finite A O] [Algebra.Etale A O] [IsDiscreteValuationRing O] [Nontrivial E]
    (q : affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm)
    (ρ : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra; O →ₐ[A] E)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hred : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra;
      pointsMap (L.geometricDilatationStage D m).carrier ρ g = L.reducedKernelIntegralModelPoint D m hm E q)
    (l : ℕ) [NeZero l] (hl : l.Prime) (hne : l ≠ 2) (hg : orderOf g = l)
    (a : O) (ha : a^l = 1)
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a^(i : ℕ)-a^(j : ℕ))) : False := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra O E := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun c => (ρ.commutes c).symm)
  obtain ⟨i,hi,s,v,w,hv,hw,heV,heW,hvw,hvv,hww,hdv,hdw,hIv,hIw,hrv,hrw,b,c,hb,hc⟩ :=
    L.cyclicPairMinimum_properties D m O l hl hne a ha hu g hg
  letI := L.residualModule D s
  have hπ : algebraMap A O D.uniformizer ≠ 0 :=
    fun h => D.uniformizer_irreducible.ne_zero
      (LocalEtaleLattice.scalarInjective (h.trans (map_zero _).symm))
  have hp : L.tensorPairing (T := O) (L.tensorNormInclusion D.uniformizer s b)
      (L.tensorNormInclusion D.uniformizer s c) = (algebraMap A O D.uniformizer)^s := by
    rw [hb,hc]; exact hvw
  have hn := (L.cyclicResidueClass_polar_one D ρ hπ s b c hp).2.1
  have he := L.cyclicResidueClass_eigen D m O ρ s g (character l a i) b (by rw [hb]; exact heV)
  rw [L.reducedKernelLift_residualAction D m hm O q ρ g hred s] at he
  have hfix : ρ (character l a i) • L.cyclicResidueClass D ρ s b = L.cyclicResidueClass D ρ s b := he.symm
  have hz : (ρ (character l a i)-1) • L.cyclicResidueClass D ρ s b = 0 := by
    rw [sub_smul (ρ (character l a i)) (1 : E) (L.cyclicResidueClass D ρ s b),one_smul,hfix,sub_self]
  have huρ : IsUnit (ρ (character l a i)-1) := by
    have hh := (CyclicCharacters.difference_unit l a hu i 1 hi).map ρ
    have h1 : character l a (1 : IntegralCyclicScheme.labels.{u} l) = 1 := by simp [character]
    simpa only [map_sub,h1,map_one] using hh
  exact hn (huρ.smul_eq_zero.mp hz)

/-- Lem5b: no same geometric U point has odd-prime order.
The preceding constructor supplies E/O/root/g/h/mu_l/spectral/minimum data. -/
theorem residualReducedKernelPoint_no_oddPrimeOrder
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) : orderOf x ≠ l := by
  intro hx
  letI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_cyclic_minimum_field D m hm K x l hl hne hx
  letI := hE
  letI := hF
  letI := hA
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  obtain ⟨j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hs⟩ := hs
  letI := hf
  letI := he
  letI := hr
  letI := hd
  obtain ⟨hv,hcomplete,ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,haord,hapow,
    hcyclic,a,ha,hred,haorder,hau,hu,hrest⟩ := hs
  letI : IsDiscreteValuationRing (AdjoinRoot p) := hv
  exact L.reducedKernelLift_oddPrime_false D m hm (AdjoinRoot p) q ρ g hg l hl hne horder a ha hu

/-- Every same geometric U point has 2-power order, using its finite-field support and odd-prime exclusion. No unipotence certificate is inferred. -/
theorem residualReducedKernelPoint_order_two_pow
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm) :
    ∃ r : ℕ, orderOf x = 2^r := by
  have hn : orderOf x ≠ 0 :=
    (L.residualReducedKernelFieldPoint_isOfFinOrder D m hm K x).orderOf_pos.ne'
  refine ⟨(orderOf x).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro l hl hd
  by_contra hne
  exact L.residualReducedKernelPoint_no_oddPrimeOrder D m hm K
    (x^(orderOf x/l)) l hl hne (orderOf_pow_orderOf_div hn hd)
end LocalDensityMass.BasedLattice
