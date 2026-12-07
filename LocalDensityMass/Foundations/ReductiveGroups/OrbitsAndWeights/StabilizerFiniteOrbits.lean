import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.StabilizerBorel

/-! # Finite stabilizer conjugation orbits (background for Milne 17.61(a))

For the full stabilizer ideal `D`, put `N = vanishingIdeal D(k)` and `P = N.identityComponent`,
as in O2. The rational points cut out by `N` are exactly those cut out by the `D`.
The finite rational component group of `G/N` then shows that `P(k)` has finite index in `D(k)`.
A point commuting with `P(k)` has a finite conjugation orbit under the `D(k)`.
The Borel comparison uses the equality `P = B.conjugate g` of whole Hopf ideals.

All finite conjugation orbit criterion results hold over an algebraically closed field in any characteristic. No smoothness,
connectedness, Borel, nilpotence or induction premise is needed for the finite-index assertion.
The point-subgroup comparison uses TauCeti (Apache-2.0),
`BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff`; finiteness uses its
`instFiniteComponentGroupPoints`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.HopfIdeal

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StabilizerFiniteOrbits

open NilpotentBorelInduction StabilizerBorel

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- Taking the vanishing ideal of the stabilizer points preserves exactly those points. -/
theorem points_vanishingIdeal (D : HopfIdeal k G) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj
        (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)))
        (CommAlgCat.of k k) =
      CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k) := by
  let S := CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)
  have hDN : D ≤ vanishingIdeal S := (le_vanishingIdeal_iff S D).mpr le_rfl
  exact le_antisymm
    (CommHopfAlgCat.quotientPointsSubgroup_antitone G.obj (CommAlgCat.of k k) hDN)
    ((le_vanishingIdeal_iff S (vanishingIdeal S)).mp le_rfl)

/-- The included point belongs to `I.identityComponent` exactly when the quotient point
belongs to the identity component computed inside `G/I`. -/
theorem mem_identityComponent_iff (I : HopfIdeal k G)
    (x : kPoints (FiniteTypeCommHopfAlgCat.quotient G I).obj) :
    (kPointsEquiv G.obj I x : kPoints G.obj) ∈
        CommHopfAlgCat.quotientPointsSubgroup G.obj I.identityComponent (CommAlgCat.of k k) ↔
      x ∈ CommHopfAlgCat.quotientPointsSubgroup
        (FiniteTypeCommHopfAlgCat.quotient G I).obj
        (HopfAlgebra.identityComponentHopfIdeal
          (k := k) (H := FiniteTypeCommHopfAlgCat.quotient G I)) (CommAlgCat.of k k) := by
  exact BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    (CommHopfAlgCat.mkQuotient G.obj I).hom (CommHopfAlgCat.mkQuotient_surjective G.obj I)
    (HopfAlgebra.identityComponentHopfIdeal
      (k := k) (H := FiniteTypeCommHopfAlgCat.quotient G I)) (CommAlgCat.of k k) x

/-- The identity-component points have finite index in the points of any closed subgroup. -/
theorem finiteIndex_identityComponent (I : HopfIdeal k G) :
    ((CommHopfAlgCat.quotientPointsSubgroup G.obj I.identityComponent (CommAlgCat.of k k)).subgroupOf
      (CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k))).FiniteIndex := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G I
  let e := kPointsEquiv G.obj I
  letI : Group (FiniteTypeCommHopfAlgCat.componentGroupPoints Q) :=
    (FiniteTypeCommHopfAlgCat.componentGroupPoints Q).str
  let f := (FiniteTypeCommHopfAlgCat.componentGroupPointsMk Q).hom.comp e.symm.toMonoidHom
  have hker : f.ker =
      (CommHopfAlgCat.quotientPointsSubgroup G.obj I.identityComponent (CommAlgCat.of k k)).subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k)) := by
    ext x
    change FiniteTypeCommHopfAlgCat.componentGroupPointsMk Q (e.symm x) = 1 ↔
      (x : kPoints G.obj) ∈
        CommHopfAlgCat.quotientPointsSubgroup G.obj I.identityComponent (CommAlgCat.of k k)
    rw [FiniteTypeCommHopfAlgCat.componentGroupPointsMk_eq_one_iff]
    have he : (e (e.symm x) : kPoints G.obj) = (x : kPoints G.obj) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    rw [← mem_identityComponent_iff G I (e.symm x), he]
  letI : Finite (FiniteTypeCommHopfAlgCat.componentGroupPoints Q) :=
    FiniteTypeCommHopfAlgCat.instFiniteComponentGroupPoints Q
  letI : Finite f.range := Finite.of_injective
    (fun x : f.range ↦ (x : FiniteTypeCommHopfAlgCat.componentGroupPoints Q)) Subtype.val_injective
  rw [← hker]
  exact Subgroup.finiteIndex_ker f

/-- The stabilizer component comparison component points have finite index in the points of the full stabilizer. -/
theorem finiteIndex_stabilizerComponent (D : HopfIdeal k G) :
    ((CommHopfAlgCat.quotientPointsSubgroup G.obj (stabilizerComponent G D)
      (CommAlgCat.of k k)).subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))).FiniteIndex := by
  let K : Subgroup (kPoints G.obj) :=
    CommHopfAlgCat.quotientPointsSubgroup G.obj (stabilizerComponent G D) (CommAlgCat.of k k)
  have h : (K.subgroupOf (CommHopfAlgCat.quotientPointsSubgroup G.obj
      (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)))
      (CommAlgCat.of k k))).FiniteIndex :=
    finiteIndex_identityComponent G
      (vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)))
  exact Eq.mp (congrArg (fun S : Subgroup (kPoints G.obj) ↦ (K.subgroupOf S).FiniteIndex)
    (points_vanishingIdeal G D)) h

/-- A point commuting with a finite-index subgroup has a finite conjugation orbit. -/
theorem finite_conjugation_range {A : Type*} [Group A] (S H : Subgroup A)
    [((H.subgroupOf S)).FiniteIndex] (z : A)
    (hz : ∀ h ∈ H, h * z = z * h) :
    (Set.range (fun d : S ↦ (d : A) * z * (d : A)⁻¹)).Finite := by
  let f : S ⧸ H.subgroupOf S → A := Quotient.lift
    (fun d : S ↦ (d : A) * z * (d : A)⁻¹) (by
      intro a b hab
      have hm' : a⁻¹ * b ∈ H.subgroupOf S := QuotientGroup.leftRel_apply.mp hab
      have hm : (a : A)⁻¹ * (b : A) ∈ H := hm'
      have hc := hz _ hm
      calc
        (a : A) * z * (a : A)⁻¹ =
            (a : A) * (((a : A)⁻¹ * (b : A)) * z) * (b : A)⁻¹ := by
          rw [hc]
          group
        _ = (b : A) * z * (b : A)⁻¹ := by group)
  have hf := Set.finite_range f
  apply hf.subset
  rintro _ ⟨d, rfl⟩
  exact ⟨QuotientGroup.mk d, rfl⟩

/-- A point commuting with the stabilizer component comparison component has a finite orbit under the full stabilizer. -/
theorem finite_stabilizer_conjugation_range (D : HopfIdeal k G) (z : kPoints G.obj)
    (hz : ∀ h ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (stabilizerComponent G D)
      (CommAlgCat.of k k), h * z = z * h) :
    (Set.range (fun d : CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k) ↦
      (d : kPoints G.obj) * z * (d : kPoints G.obj)⁻¹)).Finite := by
  letI := finiteIndex_stabilizerComponent G D
  exact finite_conjugation_range _ _ z hz

/-- Stabilizer component comparison's whole-ideal equality makes the centralizer of the conjugated Borel have finite
conjugation orbits under the full stabilizer. -/
theorem finite_conjugation_range_of_component_eq_conjugate
    (D B : HopfIdeal k G) (g : WithConv (G →ₐ[k] k))
    (hP : stabilizerComponent G D = B.conjugate g) (z : kPoints G.obj)
    (hz : ∀ h ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (B.conjugate g)
      (CommAlgCat.of k k), h * z = z * h) :
    (Set.range (fun d : CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k) ↦
      (d : kPoints G.obj) * z * (d : kPoints G.obj)⁻¹)).Finite := by
  apply finite_stabilizer_conjugation_range G D z
  simpa only [hP] using hz

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.StabilizerFiniteOrbits
