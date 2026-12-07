import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Index
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.OrbitWitness
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.StabilizerFiniteOrbits
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.FiniteOrbitCentrality

/-! # The Borel centre is central, with the strict induction hypothesis

Over an algebraically closed field of characteristic two, take a central rational point of a Borel subgroup and
conjugate it into the Borel identified with the identity component of the reduced line stabilizer.
The point has a finite conjugation orbit under the whole line stabilizer. Applying centrality from
the finite orbit and conjugating back shows that the image of the point is central in the ambient
group. The stabilizer comparison uses the strict-dimension induction hypothesis and
non-solvability of the ambient group.

The point conjugation is the one in TauCeti's `AlgebraicGroup/Hopf/PointConjugation.lean`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry WithConv TauCeti TauCeti.HopfIdeal TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelCentreCentrality
open NilpotentBorelInduction StabilizerBorel
universe u

/-- The image of a central point commutes with the entire map range. -/
theorem commute_range_of_mem_center {P Q : Type*} [Group P] [Group Q]
    (f : Q →* P) (b : Q) (hb : b ∈ Subgroup.center Q) :
    ∀ h ∈ f.range, h * f b = f b * h := by
  rintro h ⟨a, rfl⟩
  simpa only [map_mul] using congrArg f ((Subgroup.mem_center_iff.mp hb) a)

/-- Commutation transports to the conjugate subgroup. -/
theorem commute_conjugate_subgroup {P : Type*} [Group P]
    (S S' : Subgroup P) (a z : P)
    (hrel : ∀ x, a * x * a⁻¹ ∈ S' ↔ x ∈ S)
    (hz : ∀ h ∈ S, h * z = z * h) :
    ∀ h ∈ S', h * (a * z * a⁻¹) = (a * z * a⁻¹) * h := by
  intro h hh
  have hx : a⁻¹ * h * a ∈ S := (hrel _).mp (by simpa [mul_assoc] using hh)
  have hc : Commute z (a⁻¹ * h * a) := (hz _ hx).symm
  have ht := hc.map (MulAut.conj a).toMonoidHom
  have he := ht.eq.symm
  change (a * (a⁻¹ * h * a) * a⁻¹) * (a * z * a⁻¹) =
    (a * z * a⁻¹) * (a * (a⁻¹ * h * a) * a⁻¹) at he
  simpa [mul_assoc] using he

/-- Centrality of the conjugate implies centrality of the point. -/
theorem central_of_conjugate {P : Type*} [Group P] (a z : P)
    (hz : ∀ h : P, Commute (a * z * a⁻¹) h) (g : P) : Commute z g := by
  have h := congrArg (fun x : P ↦ a⁻¹ * x * a) (hz (a * g * a⁻¹)).eq
  change z * g = g * z
  simpa [mul_assoc] using h

section Orbit
variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- Use the finite conjugation orbit under the whole line stabilizer to prove centrality and then undo the conjugation. -/
theorem point_central_of_stabilizerComponent_eq_conjugate [_root_.IsReduced G]
    [IrreducibleSpace (PrimeSpectrum G)]
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (B : HopfIdeal k G) (t : WithConv (G →ₐ[k] k))
    (hP : stabilizerComponent G ((k ∙ m).stabilizerHopfIdeal G) = B.conjugate t)
    (z : kPoints G.obj)
    (hz : ∀ h ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k),
      h * z = z * h) (g : kPoints G.obj) : Commute z g := by
  let a := AlgHom.mapValue (H := G) (Algebra.ofId k (CommAlgCat.of k k)) t
  let S := CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k)
  let S' := CommHopfAlgCat.quotientPointsSubgroup G.obj (B.conjugate t) (CommAlgCat.of k k)
  have hrel : ∀ x : kPoints G.obj, a * x * a⁻¹ ∈ S' ↔ x ∈ S :=
    fun x ↦ CommHopfAlgCat.pointConjugation_mem_conjugate_iff B t (CommAlgCat.of k k) x
  have hcomm := commute_conjugate_subgroup S S' a z hrel hz
  have hfin : (FiniteOrbitCoefficients.conjugationOrbit
      (CommHopfAlgCat.quotientPointsSubgroup G.obj ((k ∙ m).stabilizerHopfIdeal G)
        (CommAlgCat.of k k)) (a * z * a⁻¹)).Finite :=
    StabilizerFiniteOrbits.finite_conjugation_range_of_component_eq_conjugate
      G ((k ∙ m).stabilizerHopfIdeal G) B t hP (a * z * a⁻¹) hcomm
  exact central_of_conjugate a z
    (fun h ↦ FiniteOrbitCentrality.point_central_of_finite_stabilizer_orbit
      G m hm hclosed (a * z * a⁻¹) hfin h) g

/-- A central Borel point is central in the ambient group under the strict-dimension induction hypothesis. -/
theorem borelCentre_central_of_strictIH
    (hs : smoothCommHopfAlgProperty k G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty k G.obj) {B : HopfIdeal k G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (hIH : ∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} k), smoothCommHopfAlgProperty k G'.obj →
      geometricallyConnectedCommHopfAlgProperty k G'.obj →
      ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal k G'.obj,
      HopfIdeal.IsBorelOverAlgClosed k G' B' →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
      geometricallySolvablePointsCommHopfAlgProperty k G'.obj)
    (hns : ¬ geometricallySolvablePointsCommHopfAlgProperty k G.obj)
    (b : kPoints (_root_.CommHopfAlgCat.quotient G.obj B))
    (hb : b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (g : kPoints G.obj) :
    Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of k k)).hom b) g := by
  letI : Algebra.Smooth k G.obj := hs
  letI : _root_.IsReduced G := isReduced_of_smooth k G.obj
  letI : IrreducibleSpace (PrimeSpectrum G) := hc.irreducibleSpace k G.obj
  obtain ⟨M, hAdd, hModule, hComodule, hFinite, m, hm, hclosed, hD, _hconj, hcontain⟩ :=
    OrbitWitness.exists_closedOrbit_of_not_geometricallySolvable (H := G) hc hns
  letI := hAdd
  letI := hModule
  letI := hComodule
  letI := hFinite
  obtain ⟨t, hP⟩ := stabilizerComponent_eq_conjugate G hs hc hB hnil hIH hD hcontain
  let f : kPoints (_root_.CommHopfAlgCat.quotient G.obj B) →* kPoints G.obj :=
    ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of k k)).hom
  change Commute (f b) g
  apply point_central_of_stabilizerComponent_eq_conjugate G m hm hclosed B t hP (f b)
  change ∀ h ∈ f.range, h * f b = f b * h
  exact commute_range_of_mem_center f b hb

end Orbit
end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelCentreCentrality
