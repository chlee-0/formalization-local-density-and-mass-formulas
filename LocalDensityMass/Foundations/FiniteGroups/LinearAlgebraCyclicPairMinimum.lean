import LocalDensityMass.Foundations.FiniteGroups.CyclicPairMinimum
import LocalDensityMass.Lattice.LinearAlgebraCyclicOppositePairing

/-! Minimum pairs in the same integral eigenspaces, with both
entire ambient pairing ideals and the mapped uniformizer. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction PolynomialCyclicSplit CyclicOppositePairing CyclicPairMinimum
variable {A F : Type u} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

variable {κ : Type u} [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ) (m : ℕ)
local instance minimumSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (O : Type u) [CommRing O] [IsDomain O] [Algebra A O]
  [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Full ambient pairing divisibility and isotropy give a preimage in the same B_s tensor lattice, without saturation. -/
theorem tensorNormInclusion_exists_of_isotropic (s : ℕ)
    (v : O ⊗[A] (Fin n → A))
    (hd : ∀ z, (algebraMap A O D.uniformizer)^s ∣ L.tensorPairing (T := O) v z)
    (hz : L.tensorPairing (T := O) v v = 0) :
    ∃ b : O ⊗[A] L.normLattice D.uniformizer s,
      L.tensorNormInclusion D.uniformizer s b = v := by
  have hpair (x y : O ⊗[A] (Fin n → A)) :
      (L.localEtaleLattice (O := O)).h (L.scalarCoordinates x) (L.scalarCoordinates y) =
        L.tensorPairing (T := O) x y :=
    L.scalarCoordinates_pairing (E := FractionRing O) LocalEtaleLattice.scalarInjective x y
  have hv : L.scalarCoordinates v ∈
      (L.localEtaleLattice (O := O)).normLattice (algebraMap A O D.uniformizer) s := by
    constructor
    · intro y
      have he := hd (L.scalarCoordinates.symm y)
      rw [← hpair, LinearEquiv.apply_symm_apply] at he
      exact he
    · change 2 * (algebraMap A O D.uniformizer)^s ∣
        (L.localEtaleLattice (O := O)).h (L.scalarCoordinates v) (L.scalarCoordinates v)
      rw [hpair,hz]
      exact dvd_zero _
  rw [← L.localEtale_norm_range D s] at hv
  obtain ⟨b,hb⟩ := hv
  refine ⟨b,L.scalarCoordinates.injective ?_⟩
  exact hb

/-- The minimum pair has both entire tensor-lattice row ideals.
The uniformizer is the same scalar image from A, with arbitrary absolute ramification. -/
def cyclicPairMinimumProperty (l : ℕ) [NeZero l] (a : O)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) : Prop :=
  let T := L.cyclicOperator D m O g
  let B := L.tensorPairing (T := O)
  let π := algebraMap A O D.uniformizer
  ∃ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 ∧
    ∃ s : ℕ, ∃ v w : O ⊗[A] (Fin n → A),
      v ≠ 0 ∧ w ≠ 0 ∧
      T v = character l a i • v ∧ T w = character l a i⁻¹ • w ∧
      B v w = π^s ∧ B v v = 0 ∧ B w w = 0 ∧
      (∀ z, π^s ∣ B v z) ∧ (∀ z, π^s ∣ B w z) ∧
      rowIdeal B v = Ideal.span {π^s} ∧ rowIdeal B w = Ideal.span {π^s} ∧
      (∀ r, (∃ z, B v z = r) ↔ π^s ∣ r) ∧
      (∀ r, (∃ z, B w z = r) ↔ π^s ∣ r) ∧
      ∃ b c : O ⊗[A] L.normLattice D.uniformizer s,
        L.tensorNormInclusion D.uniformizer s b = v ∧
        L.tensorNormInclusion D.uniformizer s c = w

/-- The faithful h-action, spectral decomposition and DVR ideal theory
construct the minimum pair. No Smith, minimum, vector or ambient-ideal certificate is received. -/
theorem cyclicPairMinimum_properties [IsDiscreteValuationRing O]
    (l : ℕ) [NeZero l] (hl : l.Prime) (hne : l ≠ 2)
    (a : O) (ha : a^l = 1)
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a^(i : ℕ)-a^(j : ℕ)))
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : orderOf g = l) : L.cyclicPairMinimumProperty D m O l a g := by
  let T := L.cyclicOperator D m O g
  let B := L.tensorPairing (T := O)
  have hn : B.Nondegenerate :=
    L.tensorPairing_nondegenerate (LocalEtaleLattice.scalarInjective (A := A) (O := O))
  have hs : B.IsSymm := baseChange_symmetric L.h L.h_symmetric
  have hB : ∀ x y, B (T x) (T y) = B x y :=
    fun x y => (L.smoothTensorPoints D m O g).property x y
  have hT := L.cyclicOperator_pow D m O l g hg
  have hπ : Irreducible (algebraMap A O D.uniformizer) :=
    LocalEtaleResidue.localUniformizer_irreducible D.uniformizer
      D.uniformizer_irreducible.ne_zero D.uniformizer_irreducible.maximalIdeal_eq
  obtain ⟨i,hi,x,hx,hex⟩ := CyclicCharacterProjectors.exists_nontrivial_eigen l a ha hu T hT
    (L.cyclicOperator_ne_one D m O l hl.ne_one g hg)
  have he : ∃ x : T.eigenspace (character l a i), x ≠ 0 :=
    ⟨⟨x,Module.End.mem_eigenspace_iff.mpr hex⟩,fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨s,v,w,hv,hw,hvw,hdv,hdw,hIv,hIw,hrv,hrw⟩ :=
    opposite_pair l a ha hu T hT (algebraMap A O D.uniformizer) hπ B hn hs hB i he
  have hodd : Odd l := Nat.odd_iff.mpr (hl.eq_two_or_odd.resolve_left hne)
  have hvi := Module.End.mem_eigenspace_iff.mp v.property
  have hwi := Module.End.mem_eigenspace_iff.mp w.property
  have hvv : B v.val v.val = 0 :=
    CyclicCharacterProjectors.pairing_orthogonal l a ha hu T B hB i i
      (CyclicCharacters.label_square_ne_one l hodd i hi) v.val v.val hvi hvi
  have hww : B w.val w.val = 0 :=
    CyclicCharacterProjectors.pairing_orthogonal l a ha hu T B hB i⁻¹ i⁻¹
      (CyclicCharacters.label_square_ne_one l hodd i⁻¹ (by simpa using hi)) w.val w.val hwi hwi
  obtain ⟨b,hb⟩ := L.tensorNormInclusion_exists_of_isotropic D O s v.val hdv hvv
  obtain ⟨c,hc⟩ := L.tensorNormInclusion_exists_of_isotropic D O s w.val hdw hww
  exact ⟨i,hi,s,v.val,w.val,hv,hw,hvi,hwi,hvw,hvv,hww,hdv,hdw,hIv,hIw,hrv,hrw,b,c,hb,hc⟩

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance minimumResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance minimumReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance minimumReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- The same geometric point constructs E/O/root/g/mu_l and all
old spectral witnesses, the opposite fraction pairings and both full ambient minimum-pair ideals. -/
theorem residualReducedKernelPoint_cyclic_minimum_field
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
    (x : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualReducedKernelObject D m hm)
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) (hx : orderOf x = l) :
    letI : NeZero l := ⟨hl.ne_zero⟩
    ∃ E : Type u, ∃ hE : Field E, ∃ hF : Finite E, ∃ hA : Algebra κ E,
      letI := hE
      letI := hF
      letI := hA
      letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
      ∃ j : E →ₐ[κ] K, Function.Injective j ∧
        ∃ q : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm,
          ∃ z : E, orderOf z = l ∧
            AffineEtaleReduction.affineMap j ≫ q = x ∧
            orderOf q = orderOf x ∧
            orderOf (q ≫ L.residualReducedKernelSourceInclusion D m hm) = orderOf x ∧
            orderOf (j z) = l ∧
            (∀ r : NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm),
              j (AffineEtaleReduction.coordinates _ (q ≫
                (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) =
                  AffineEtaleReduction.coordinates _ (x ≫
                    (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r) ∧
            ∃ p : Polynomial A, p.Monic ∧ ∃ hf : Module.Finite A (AdjoinRoot p),
              ∃ he : Algebra.Etale A (AdjoinRoot p), letI := hf; letI := he;
              ∃ hr : IsLocalRing (AdjoinRoot p), ∃ hd : IsDomain (AdjoinRoot p),
                letI := hr
                letI := hd
                IsDiscreteValuationRing (AdjoinRoot p) ∧
                  IsAdicComplete (maximalIdeal (AdjoinRoot p)) (AdjoinRoot p) ∧
                  ∃ ρ : AdjoinRoot p →ₐ[A] E, Function.Surjective ρ ∧
                    RingHom.ker ρ.toRingHom = maximalIdeal (AdjoinRoot p) ∧
                    (maximalIdeal A).map (algebraMap A (AdjoinRoot p)) = maximalIdeal (AdjoinRoot p) ∧
                    Ideal.ramificationIdx'
                      (maximalIdeal A) (maximalIdeal (AdjoinRoot p)) = 1 ∧
                    ∃ hunit : IsUnit (l : AdjoinRoot p),
                    (∃! a : AdjoinRoot p, a ^ l = 1 ∧ ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
                      ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ))) ∧
                      ∃ g : AffineEtaleReduction.affine (A := A) (AdjoinRoot p) ⟶
                        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier,
                        AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier ρ g =
                          L.reducedKernelIntegralModelPoint D m hm E q ∧ g ^ l = 1 ∧ ∃ hg : orderOf g = l,
                            orderOf (L.smoothTensorPoints D m (AdjoinRoot p) g) = l ∧
                            (L.smoothTensorPoints D m (AdjoinRoot p) g) ^ l = 1 ∧
                            letI := IntegralCyclicScheme.constantGroup (AdjoinRoot p) l
                            letI := IntegralCyclicScheme.targetGroup (A := A)
                              (L.geometricDilatationStage D m).carrier (AdjoinRoot p)
                            IsMonHom (L.integralCyclicGroupMorphism D m (AdjoinRoot p) l g hg) ∧
                            ∃ a : AdjoinRoot p, ∃ ha : a ^ l = 1, ρ a = z ∧ orderOf a = l ∧ IsUnit a ∧
                              ∃ hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)),
                                letI := PolynomialCyclicSplit.schemeGroup l a ha hu
                                IsMonHom (IntegralMuScheme.morphism
                                  (L.geometricDilatationStage D m).carrier (AdjoinRoot p) l a ha hu g hg) ∧
                                (IntegralCyclicScheme.points (A := A)
                                  (L.geometricDilatationStage D m).carrier (AdjoinRoot p) (AdjoinRoot p))
                                  (IntegralMuScheme.labelledPoint (AdjoinRoot p) l a ha hu
                                    (Multiplicative.ofAdd (1 : ZMod l)) ≫
                                    IntegralMuScheme.morphism (L.geometricDilatationStage D m).carrier
                                      (AdjoinRoot p) l a ha hu g hg) = g ∧
                                AffineEtaleReduction.coordinates
                                  (PolynomialCyclicSplit.coordinate (O := AdjoinRoot p) l)
                                  (IntegralMuScheme.labelledPoint (AdjoinRoot p) l a ha hu
                                    (Multiplicative.ofAdd (1 : ZMod l)))
                                  (AdjoinRoot.root (PolynomialCyclicSplit.polynomial (O := AdjoinRoot p) l)) = a ∧
                                let T := L.cyclicOperator D m (AdjoinRoot p) g
                                let hT := L.cyclicOperator_pow D m (AdjoinRoot p) l g hg
                                let P := CyclicCharacterProjectors.projector l a ha hu T hT
                                (∑ i, P i = 1) ∧
                                (∀ i j, P i * P j = if i = j then P i else 0) ∧
                                (∀ i, P i = CyclicCharacters.inverseOrder l hunit •
                                  (∑ r ∈ Finset.range l, character l a i⁻¹ ^ r • T ^ r)) ∧
                                (∀ i, T.eigenspace (character l a i) = LinearMap.range (P i)) ∧
                                Nonempty (((AdjoinRoot p) ⊗[A] (Fin n → A)) ≃ₗ[(AdjoinRoot p)]
                                  ((i : IntegralCyclicScheme.labels.{u} l) → T.eigenspace (character l a i))) ∧
                                (∀ i, Module.Finite (AdjoinRoot p) (T.eigenspace (character l a i)) ∧
                                  Module.Free (AdjoinRoot p) (T.eigenspace (character l a i))) ∧
                                (∀ i j : IntegralCyclicScheme.labels.{u} l, i*j ≠ 1 →
                                  ∀ x y : (AdjoinRoot p) ⊗[A] (Fin n → A), T x = character l a i • x → T y = character l a j • y →
                                    L.tensorPairing (T := (AdjoinRoot p)) x y = 0) ∧
                                (∀ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 →
                                  ∀ x y : (AdjoinRoot p) ⊗[A] (Fin n → A), T x = character l a i • x → T y = character l a i • y →
                                    L.tensorPairing (T := (AdjoinRoot p)) x y = 0) ∧
                                (∃ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 ∧
                                  ∃ x : (AdjoinRoot p) ⊗[A] (Fin n → A), x ≠ 0 ∧ T x = character l a i • x) ∧
                                L.cyclicOppositeProperty D m (AdjoinRoot p) l a g ∧
                                L.cyclicPairMinimumProperty D m (AdjoinRoot p) l a g := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨E,hE,hF,hA,hs⟩ := L.residualReducedKernelPoint_integral_mu_scheme_field D m hm K x l hl hne hx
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
    hcyclic,a,ha,hred,haorder,hau,hu,hmon,hgen,hrootval⟩ := hs
  letI : IsDiscreteValuationRing (AdjoinRoot p) := hv
  refine ⟨E,hE,hF,hA,j,hj,q,z,hz,hq,ho,hsord,hjz,hc,p,hp,hf,he,hr,hd,hv,hcomplete,
    ρ,hρ,hker,hmax,hram,hunit,hroot,g,hg,hpow,horder,haord,hapow,hcyclic,
    a,ha,hred,haorder,hau,hu,hmon,hgen,hrootval,?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    L.cyclicSpectral_properties D m (AdjoinRoot p) l hl hne a ha hu hunit g horder
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,
    L.cyclicOpposite_properties D m (AdjoinRoot p) l
      (Nat.odd_iff.mpr (hl.eq_two_or_odd.resolve_left hne)) a ha hu g horder,
    L.cyclicPairMinimum_properties D m (AdjoinRoot p) l hl hne a ha hu g horder⟩


end LocalDensityMass.BasedLattice
