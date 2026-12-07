import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicHomLimit
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.AdicPointLimit
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitConjugation

/-! Conrad, Corollary B.3.5, p. 292, for (H = D_A(M)).
This supplies passage to the limit for Conrad's Corollary B.3.5.
The input is exactly the existence and congruence-kernel transitivity on each
square-zero step. The compatible conjugators are constructed by first lifting
a point by smoothness and then correcting it by a point reducing to the unit. -/

noncomputable section

open WithConv

namespace LocalDensityMass.Foundations.ConradB35

universe u

variable {A R M : Type u} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommGroup M] (J : Ideal A) [IsNoetherianRing A] [IsAdicComplete J A]

/-- The levelwise existence conclusion of B.2.6 and the degree-two vanishing
input to B.3.5. The desired lift is a morphism between the scalar extensions. -/
theorem of_inputs_split_exists
    (liftStep : ∀ n, Function.Surjective (stepHom (R := R) (M := M) J n))
    (f₀ : StageHom (R := R) (M := M) J 0) :
    ∃ f : R →ₐc[A] MonoidAlgebra A M, reduceHom J 0 f = f₀ := by
  choose next hnext using fun n f => liftStep n f
  let stages : ∀ n, StageHom (R := R) (M := M) J n :=
    Nat.rec (motive := fun n => StageHom (R := R) (M := M) J n) f₀ next
  let x : SplitFamily J R M := ⟨stages, fun n => hnext n (stages n)⟩
  let e := adicSplitHomLimit (R := R) (M := M) J
  refine ⟨e.symm x, ?_⟩
  change (e (e.symm x)).val 0 = x.val 0
  exact congrArg (fun y : SplitFamily J R M => y.val 0) (e.apply_symm_apply x)

private theorem reduce_conjugateSplit (n : ℕ) (g : Point A R (Level J (n + 1)))
    (f : StageHom (R := R) (M := M) J (n + 1)) :
    toConv (restrictSplit (stepHom J n (conjugateSplit g f))) =
      conjugateCoordinates (stepPoint J n g) (restrictSplit (stepHom J n f)) := by
  change toConv (restrictSplit (changeSplit (transition J n) (conjugateSplit g f))) =
    conjugateCoordinates (AlgHom.mapValue (transition J n) g)
      (restrictSplit (changeSplit (transition J n) f))
  simp only [restrictSplit_changeSplit]
  rw [← mapValue_conjugateCoordinates, ← restrictSplit_conjugateSplit] <;> rfl

/-- The levelwise transitivity conclusion of B.2.6 applied using degree-one
vanishing. At every adjacent level it is transitivity under the kernel of the
point reduction. -/
def StepTransitivity : Prop :=
  ∀ n, ∀ f f' : StageHom (R := R) (M := M) J (n + 1),
    stepHom J n f = stepHom J n f' →
      ∃ c : Point A R (Level J (n + 1)), stepPoint J n c = 1 ∧
        conjugateCoordinates c (restrictSplit f) = toConv (restrictSplit f')

private theorem nextConjugator [Algebra.FormallySmooth A R]
    (transStep : StepTransitivity (R := R) (M := M) J)
    (f f' : R →ₐc[A] MonoidAlgebra A M) (n : ℕ)
    (g : Point A R (Level J n))
    (hg : conjugateCoordinates g (restrictSplit (reduceHom J n f)) =
      toConv (restrictSplit (reduceHom J n f'))) :
    ∃ g' : Point A R (Level J (n + 1)), stepPoint J n g' = g ∧
      conjugateCoordinates g' (restrictSplit (reduceHom J (n + 1) f)) =
        toConv (restrictSplit (reduceHom J (n + 1) f')) := by
  obtain ⟨v, hv⟩ := stepPoint_surjective (R := R) J n g
  let F := reduceHom J (n + 1) f
  let F' := reduceHom J (n + 1) f'
  have hstep : stepHom J n (conjugateSplit v F) = stepHom J n F' := by
    apply restrictSplit_injective
    apply WithConv.toConv_injective
    rw [reduce_conjugateSplit, hv]
    simpa only [F, F', stepHom_reduceHom] using hg
  obtain ⟨c, hc, hconj⟩ := transStep n (conjugateSplit v F) F' hstep
  refine ⟨c * v, by rw [map_mul, hc, hv, one_mul], ?_⟩
  rw [conjugateCoordinates_mul]
  change conjugateCoordinates c (conjugateCoordinates v (restrictSplit F)).ofConv = _
  rw [← restrictSplit_conjugateSplit]
  exact hconj

/-- Assemble the compatible conjugators, beginning with the identity in the
residue group. Equality is checked on the entire coordinate maps. -/
theorem of_inputs_split_conjugate [Algebra.FormallySmooth A R]
    (transStep : StepTransitivity (R := R) (M := M) J)
    (f f' : R →ₐc[A] MonoidAlgebra A M) (h₀ : reduceHom J 0 f = reduceHom J 0 f') :
    ∃ g : Point A R A, reducePoint J 0 g = 1 ∧
      conjugateCoordinates g f.toAlgHom = toConv f'.toAlgHom := by
  let Good (n : ℕ) := {g : Point A R (Level J n) //
    conjugateCoordinates g (restrictSplit (reduceHom J n f)) =
      toConv (restrictSplit (reduceHom J n f'))}
  have hnext (n : ℕ) (g : Good n) : ∃ v : Good (n + 1), stepPoint J n v.val = g.val := by
    obtain ⟨v, hv, he⟩ := nextConjugator J transStep f f' n g.val g.property
    exact ⟨⟨v, he⟩, hv⟩
  choose next hcompat using hnext
  let initial : Good 0 := ⟨1, by rw [h₀, conjugateCoordinates_one]⟩
  let gs : ∀ n, Good n := Nat.rec (motive := Good) initial next
  let x : PointFamily J R :=
    ⟨fun n => (gs n).val, fun n => hcompat n (gs n)⟩
  let e := adicPointLimit (R := R) J
  let g := e.symm x
  have hg (n : ℕ) : reducePoint J n g = (gs n).val :=
    congrArg (fun y : PointFamily J R => y.val n)
      (e.apply_symm_apply x)
  refine ⟨g, (hg 0).trans (show (gs 0).val = 1 from rfl), ?_⟩
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro r
  apply splitValue_ext_of_reductions J
  intro n
  have hh : AlgHom.mapValue (MonoidAlgebra.mapAlgHom M (projection J n))
      (conjugateCoordinates g f.toAlgHom) =
        AlgHom.mapValue (MonoidAlgebra.mapAlgHom M (projection J n)) (toConv f'.toAlgHom) := by
    rw [mapValue_conjugateCoordinates]
    change conjugateCoordinates (reducePoint J n g) _ = _
    rw [hg]
    simpa only [restrictSplit_reduceHom, AlgHom.mapValue_apply, WithConv.ofConv_toConv] using
      (gs n).property
  exact congrArg (fun p => p.ofConv r) hh

/-- Split passage to the limit in Corollary B.3.5. For a complete local ring take
(J = 𝔪), so level zero is the residue fiber. The two hypotheses are
the respective levelwise conclusions of B.2.6 with B.2.4 in degrees two and one. -/
theorem splitCorollary [Algebra.FormallySmooth A R]
    (liftStep : ∀ n, Function.Surjective (stepHom (R := R) (M := M) J n))
    (transStep : StepTransitivity (R := R) (M := M) J)
    (f₀ : StageHom (R := R) (M := M) J 0) :
    (∃ f : R →ₐc[A] MonoidAlgebra A M, reduceHom J 0 f = f₀) ∧
    (∀ f f' : R →ₐc[A] MonoidAlgebra A M, reduceHom J 0 f = f₀ →
      reduceHom J 0 f' = f₀ → ∃ g : Point A R A, reducePoint J 0 g = 1 ∧
        conjugateCoordinates g f.toAlgHom = toConv f'.toAlgHom) :=
  ⟨of_inputs_split_exists J liftStep f₀,
    fun f f' hf hf' => of_inputs_split_conjugate J transStep f f' (hf.trans hf'.symm)⟩

end LocalDensityMass.Foundations.ConradB35
