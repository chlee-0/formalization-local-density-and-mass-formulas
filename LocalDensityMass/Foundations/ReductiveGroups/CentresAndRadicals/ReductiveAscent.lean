import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.RadicalCandidateDescent
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.HopfReductiveSelfCentralizing
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Reductivity ascends along every field extension

* `geometricRadical_trivial`: if the unipotent radical of `H` over `AlgebraicClosure k` is
 trivial, then so is its radical over every algebraically closed `k`-algebra `Ω` (descent of the radical candidate
 over `AlgebraicClosure k → Ω`, transported by TauCeti's tower isomorphism).
* `reductive_baseChange`: TauCeti `reductiveCommHopfAlgProperty k H` implies
 `reductiveCommHopfAlgProperty K (H.baseChange K)` for ANY field extension `K/k` (step (A)).
* `hopfReductiveSelfCentralizing_of_maximalTorusCentralizer`: composition only, with an
 explicit premise and no admission: if every reductive group over every algebraically closed
 field has self-centralizing maximal tori (Milne 17.61(a), not proved here), then the Hopf-algebra self-centralizing criterion input `HopfReductiveSelfCentralizing k` holds. -/

open CategoryTheory TauCeti
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.ReductiveAscent

universe u

noncomputable section

/-- Triviality of the unipotent radical is invariant under isomorphisms. -/
theorem unipotentRadical_eq_augmentation_of_iso {K : Type u} [Field K]
    {X Y : FiniteTypeCommHopfAlgCat.{u, u} K} (e : X ≅ Y)
    (hX : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal X =
      HopfIdeal.augmentation K X) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Y =
      HopfIdeal.augmentation K Y := by
  rw [← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal e.symm, hX]
  exact HopfIdeal.comapOfSurjective_augmentation _ _

/-- The geometric radical is trivial over every algebraically closed `k`-algebra once it is
trivial over `AlgebraicClosure k`. -/
theorem geometricRadical_trivial {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hk : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) =
      HopfIdeal.augmentation (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := Ω) H) =
      HopfIdeal.augmentation Ω (FiniteTypeCommHopfAlgCat.baseChange (K := Ω) H) := by
  let ι : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure k) Ω := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) Ω :=
    IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have h1 := RadicalCandidateDescent.unipotentRadical_baseChange_eq_augmentation
    (k := AlgebraicClosure k) (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
    (K := Ω) hk
  exact unipotentRadical_eq_augmentation_of_iso
    (X := FiniteTypeCommHopfAlgCat.baseChange (K := Ω)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))
    (Y := FiniteTypeCommHopfAlgCat.baseChange (K := Ω) H)
    (ObjectProperty.isoMk _ (TauCeti.CommHopfAlgCat.baseChangeTowerIso k Ω H.obj)) h1

/-- Reductivity ascent = step (A): reductivity ascends along every field extension. -/
theorem reductive_baseChange {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : reductiveCommHopfAlgProperty k H) (K : Type u) [Field K] [Algebra k K] :
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  obtain ⟨hsm, hconn, hrad⟩ :=
    (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
      k H).mp hH
  refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
    K _).mpr ⟨?_, ?_, ?_⟩
  · exact @Algebra.Smooth.baseChange k _ H K _ _ _ _ hsm
  · exact geometricallyConnectedCommHopfAlgProperty.baseChange k K H.obj hconn
  · have h1 := geometricRadical_trivial H hrad (AlgebraicClosure K)
    exact unipotentRadical_eq_augmentation_of_iso
      (X := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K) H)
      (Y := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K)
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
      (ObjectProperty.isoMk _
        (TauCeti.CommHopfAlgCat.baseChangeTowerIso k (AlgebraicClosure K) H.obj).symm) h1

/-- Composition only (explicit premise, no admission): Milne 17.61(a) over every algebraically
closed field, together with the proved ascent (A), gives the Hopf-algebra self-centralizing criterion input. -/
theorem hopfReductiveSelfCentralizing_of_maximalTorusCentralizer (k : Type u) [Field k]
    (hB : ∀ (K : Type u) [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K),
      reductiveCommHopfAlgProperty K L → MaximalTorusSelfCentralizing K L) :
    HopfReductiveSelfCentralizing k :=
  fun H hH K _ _ _ => hB K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
    (reductive_baseChange H hH K)

end

end LocalDensityMass.Foundations.ReductiveGroups.ReductiveAscent
