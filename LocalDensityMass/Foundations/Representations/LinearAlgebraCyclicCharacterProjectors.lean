import LocalDensityMass.Foundations.Representations.CyclicCharacterProjectors
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.LinearAlgebraIntegralMuScheme

/-! The integral h-isometry has the cyclic Fourier projectors
and a full finite free eigenspace decomposition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial Module
open scoped TensorProduct CategoryTheory.MonObj BigOperators
universe u

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction PolynomialCyclicSplit
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance characterSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
variable (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O]

/-- The faithful h-tensor action as a full endomorphism representation. -/
def cyclicOperator :
    (affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) →*
      Module.End O (O ⊗[A] (Fin n → A)) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (L.tensorOrthogonalGroup (T := O)).subtype).comp
      (L.smoothTensorPoints D m O).toMonoidHom

/-- All vector values retain the tensor isometry. -/
theorem cyclicOperator_apply
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (x : O ⊗[A] (Fin n → A)) :
    L.cyclicOperator D m O g x = (L.smoothTensorPoints D m O g).val x := rfl

/-- Faithfulness uses the smooth-integral source action, with all scalars. -/
theorem cyclicOperator_injective : Function.Injective (L.cyclicOperator D m O) := by
  intro g h he
  apply (L.smoothTensorPoints D m O).injective
  apply Subtype.ext
  ext x
  exact LinearMap.congr_fun he x

/-- Exact source order gives the full endomorphism l-power equation. -/
theorem cyclicOperator_pow (l : ℕ)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : orderOf g = l) : (L.cyclicOperator D m O g) ^ l = 1 := by
  rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]

/-- The group point of prime order acts nontrivially on the tensor lattice. -/
theorem cyclicOperator_ne_one (l : ℕ) (hl : l ≠ 1)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : orderOf g = l) : L.cyclicOperator D m O g ≠ 1 := by
  intro he
  have hg1 : g = 1 := L.cyclicOperator_injective D m O (he.trans (map_one _).symm)
  rw [hg1,orderOf_one] at hg
  exact hl hg.symm

/-- The same integral point has all Fourier projector identities,
finite free eigenspaces, h orthogonality and a nontrivial eigenspace. -/
theorem cyclicSpectral_properties [Nontrivial O] [IsDomain O] [IsPrincipalIdealRing O]
    (l : ℕ) [NeZero l] (hl : l.Prime) (hne : l ≠ 2)
    (a : O) (ha : a ^ l = 1)
    (hu : ∀ i j : Fin l, i ≠ j → IsUnit (a ^ (i : ℕ) - a ^ (j : ℕ)))
    (hlunit : IsUnit (l : O))
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : orderOf g = l) :
    let T := L.cyclicOperator D m O g
    let hT := L.cyclicOperator_pow D m O l g hg
    let P := CyclicCharacterProjectors.projector l a ha hu T hT
    (∑ i, P i = 1) ∧
    (∀ i j, P i * P j = if i = j then P i else 0) ∧
    (∀ i, P i = CyclicCharacters.inverseOrder l hlunit •
      (∑ r ∈ Finset.range l, character l a i⁻¹ ^ r • T ^ r)) ∧
    (∀ i, T.eigenspace (character l a i) = LinearMap.range (P i)) ∧
    Nonempty ((O ⊗[A] (Fin n → A)) ≃ₗ[O]
      ((i : IntegralCyclicScheme.labels.{u} l) → T.eigenspace (character l a i))) ∧
    (∀ i, Module.Finite O (T.eigenspace (character l a i)) ∧
      Module.Free O (T.eigenspace (character l a i))) ∧
    (∀ i j : IntegralCyclicScheme.labels.{u} l, i*j ≠ 1 →
      ∀ x y : O ⊗[A] (Fin n → A), T x = character l a i • x → T y = character l a j • y →
        L.tensorPairing (T := O) x y = 0) ∧
    (∀ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 →
      ∀ x y : O ⊗[A] (Fin n → A), T x = character l a i • x → T y = character l a i • y →
        L.tensorPairing (T := O) x y = 0) ∧
    (∃ i : IntegralCyclicScheme.labels.{u} l, i ≠ 1 ∧
      ∃ x : O ⊗[A] (Fin n → A), x ≠ 0 ∧ T x = character l a i • x) := by
  let T := L.cyclicOperator D m O g
  let hT := L.cyclicOperator_pow D m O l g hg
  letI : Module.Finite O (O ⊗[A] (Fin n → A)) := Module.Finite.of_basis (L.tensorBasis (T := O))
  letI : Module.Free O (O ⊗[A] (Fin n → A)) := Module.Free.of_basis (L.tensorBasis (T := O))
  have hB (x y : O ⊗[A] (Fin n → A)) :
      L.tensorPairing (T := O) (T x) (T y) = L.tensorPairing (T := O) x y :=
    (L.smoothTensorPoints D m O g).property x y
  have horth := CyclicCharacterProjectors.pairing_orthogonal l a ha hu T
    (L.tensorPairing (T := O)) hB
  refine ⟨CyclicCharacterProjectors.projector_sum l a ha hu T hT,
    CyclicCharacterProjectors.projector_mul l a ha hu T hT,
    CyclicCharacterProjectors.projector_fourier l a ha hu T hT hlunit,
    CyclicCharacterProjectors.eigenspace_eq_range l a ha hu T hT,
    ⟨CyclicCharacterProjectors.decomposition l a ha hu T hT⟩,
    CyclicCharacterProjectors.eigenspace_finite_free l a T, horth, ?_, ?_⟩
  · intro i hi x y hx hy
    exact horth i i (CyclicCharacters.label_square_ne_one l (Nat.odd_iff.mpr (hl.eq_two_or_odd.resolve_left hne)) i hi)
      x y hx hy
  · exact CyclicCharacterProjectors.exists_nontrivial_eigen l a ha hu T hT
      (L.cyclicOperator_ne_one D m O l hl.ne_one g hg)

variable (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance characterResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance characterReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance characterReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

/-- Geometric point, field, complete DVR, primitive root and full
integral isometry construct all Fourier projectors and h eigenspaces. -/
theorem residualReducedKernelPoint_cyclic_spectral_field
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
                                  ∃ x : (AdjoinRoot p) ⊗[A] (Fin n → A), x ≠ 0 ∧ T x = character l a i • x) := by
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
  exact L.cyclicSpectral_properties D m (AdjoinRoot p) l hl hne a ha hu hunit g horder

end LocalDensityMass.BasedLattice
