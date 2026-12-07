import LocalDensityMass.Lattice.CyclicOppositePairing
import LocalDensityMass.Foundations.Representations.LinearAlgebraCyclicCharacterProjectors

/-! Opposite pairings on the fraction extensions of the same
integral eigenspaces. The determinant supplies nondegeneracy. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction PolynomialCyclicSplit CyclicOppositePairing
variable {A F : Type u} [CommRing A] [IsDomain A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- The same Gram determinant gives scalar-tensor nondegeneracy. -/
theorem tensorPairing_nondegenerate {O : Type u} [CommRing O] [IsDomain O] [Algebra A O]
    (hinj : Function.Injective (algebraMap A O)) : (L.tensorPairing (T := O)).Nondegenerate := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (L.tensorBasis (T := O))).2
  rw [L.tensorPairing_matrix]
  have hA : L.gram.det ≠ 0 := by
    intro h
    apply L.generic_det_ne_zero
    have hd := RingHom.map_det (algebraMap A F) L.gram
    simpa only [RingHom.mapMatrix_apply, h, map_zero] using hd.symm
  have hd : algebraMap A O L.gram.det = (L.gram.map (algebraMap A O)).det := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_det (algebraMap A O) L.gram
  rw [← hd]
  exact fun h => hA (hinj (h.trans (map_zero _).symm))

variable {κ : Type u} [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ) (m : ℕ)
local instance oppositeSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (O : Type u) [CommRing O] [IsDomain O] [Algebra A O]
  [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]

/-- source-point opposite geometry, on tensor extensions of the integral kernels. -/
def cyclicOppositeProperty (l : ℕ) [NeZero l] (a : O)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) : Prop :=
  let T := L.cyclicOperator D m O g
  let B := L.tensorPairing (T := O)
  let K := FractionRing O
  (B.baseChange K).Nondegenerate ∧
  (∀ i : IntegralCyclicScheme.labels.{u} l,
    Function.Bijective (extendedPairing (K := K) l a T B i i⁻¹) ∧
      Function.Bijective (extendedPairing (K := K) l a T B i i⁻¹).flip) ∧
  (∀ (i : IntegralCyclicScheme.labels.{u} l) (x : K ⊗[O] T.eigenspace (character l a i)),
    (labelledEigenBaseChange (K := K) l a T i x).val =
      (T.eigenspace (character l a i)).subtype.baseChange K x) ∧
  (∀ i : IntegralCyclicScheme.labels.{u} l,
    ((B.baseChange K).restrict
      (Module.End.eigenspace (T.baseChange K) (algebraMap O K (character l a i)) ⊔
        Module.End.eigenspace (T.baseChange K) (algebraMap O K (character l a i⁻¹)))).Nondegenerate) ∧
  (∀ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 →
    ∀ x y : K ⊗[O] T.eigenspace (character l a i),
      extendedPairing (K := K) l a T B i i x y = 0)

/-- The h-determinant and isometry derive every perfect
opposite pairing over Frac(O), with every scalar inclusion retained. -/
theorem cyclicOpposite_properties (l : ℕ) [NeZero l] (hodd : Odd l)
    (a : O) (ha : a ^ l = 1)
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : orderOf g = l) : L.cyclicOppositeProperty D m O l a g := by
  let T := L.cyclicOperator D m O g
  let B := L.tensorPairing (T := O)
  let K := FractionRing O
  letI : Module.Finite O (O ⊗[A] (Fin n → A)) := Module.Finite.of_basis (L.tensorBasis (T := O))
  letI : FiniteDimensional K (K ⊗[O] (O ⊗[A] (Fin n → A))) :=
    Module.Finite.of_basis ((L.tensorBasis (T := O)).baseChange K)
  have hn : (B.baseChange K).Nondegenerate := baseChange_nondegenerate B
    (L.tensorBasis (T := O)) (IsFractionRing.injective O K)
      (L.tensorPairing_nondegenerate (LocalEtaleLattice.scalarInjective (A := A) (O := O)))
  have hs : B.IsSymm := baseChange_symmetric L.h L.h_symmetric
  have hB : ∀ x y, B (T x) (T y) = B x y :=
    fun x y => (L.smoothTensorPoints D m O g).property x y
  have hT := L.cyclicOperator_pow D m O l g hg
  have haK : algebraMap O K a ^ l = 1 := by rw [← map_pow, ha, map_one]
  have huK : ∀ i j : Fin l, i ≠ j →
      IsUnit ((algebraMap O K a) ^ (i : ℕ) - (algebraMap O K a) ^ (j : ℕ)) := by
    intro i j h
    simpa only [map_sub, map_pow] using (hu i j h).map (algebraMap O K)
  have hTK : (T.baseChange K) ^ l = 1 := by rw [← LinearMap.baseChange_pow, hT]; simp
  have hsK := baseChange_symmetric (S := K) B hs
  have hBK := baseChange_preserves (S := K) T B hB
  refine ⟨hn, ?_, labelledEigenBaseChange_val l a T, ?_, ?_⟩
  · intro i
    exact extended_perfect l a T ha hu hT B hn hs hB i i⁻¹ (mul_inv_cancel i)
  · intro i
    have h := opposite_sum_nondegenerate l (algebraMap O K a) haK huK (T.baseChange K) hTK
      (B.baseChange K) hn hsK hBK i
    rw [character_map (O := O) (K := K) l a i,
      character_map (O := O) (K := K) l a i⁻¹] at h
    exact h
  · intro i hi x y
    apply extended_isotropic_of_integral l a T B i _ x y
    intro v w
    exact CyclicCharacterProjectors.pairing_orthogonal l a ha hu T B hB i i
      (CyclicCharacters.label_square_ne_one l hodd i hi) v.val w.val
      (Module.End.mem_eigenspace_iff.mp v.property) (Module.End.mem_eigenspace_iff.mp w.property)

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance oppositeResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance oppositeReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance oppositeReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- The same geometric point constructs E/O/root/g/mu_l and all
old spectral witnesses, plus the perfect opposite pairings over Frac(O). -/
theorem residualReducedKernelPoint_cyclic_opposite_field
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
                                L.cyclicOppositeProperty D m (AdjoinRoot p) l a g := by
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
      (Nat.odd_iff.mpr (hl.eq_two_or_odd.resolve_left hne)) a ha hu g horder⟩


end LocalDensityMass.BasedLattice
