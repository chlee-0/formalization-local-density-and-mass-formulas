import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.WholeStabilizerDescent

/-! # Constancy on the same closed projective orbit

A closed projective orbit of a reduced irreducible affine group is proper and integral.
Over an algebraically closed field, every global section is scalar by Mathlib's
integrality theorem for global sections over an affine base. Pulling back along the orbit
map makes the descended coordinate scalar on the group.

In characteristic two this applies to the powered conjugation coefficients. The descent
uses the whole line stabilizer, with finiteness of the conjugation orbit as a hypothesis.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ClosedOrbitConstancy
universe u

/-- Integral global sections over a closed field are scalar; no finite-type premise. -/
theorem scalar_sections {k : Type u} [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) [IsIntegral X] (b : X ⟶ Spec (.of k)) [UniversallyClosed b]
    (t : Γ(X, ⊤)) :
    ∃ c : k, b.appTop ((Scheme.ΓSpecIso (.of k)).inv c) = t := by
  let F := (Scheme.ΓSpecIso (.of k)).inv ≫ b.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed b
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral F.hom hF).2 t

/-- Scalar sections remain the same scalars after the base-compatible pullback. -/
theorem scalar_pullback {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [Algebra k H] (X : Scheme.{u}) [IsIntegral X]
    (b : X ⟶ Spec (.of k)) [UniversallyClosed b]
    (q : Spec (.of H) ⟶ X)
    (hq : q ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k H))) (t : Γ(X, ⊤)) :
    ∃ c : k, (Scheme.ΓSpecIso (.of H)).hom (q.appTop t) = algebraMap k H c := by
  obtain ⟨c, hc⟩ := scalar_sections X b t
  refine ⟨c, ?_⟩
  have he := congrArg (fun f : Spec (.of H) ⟶ Spec (.of k) ↦
    f.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) hq
  rw [Scheme.Hom.comp_appTop] at he
  change q.appTop (b.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) = _ at he
  rw [hc] at he
  rw [he]
  have hn := congrArg (fun f : Γ(Spec (.of k), ⊤) ⟶ CommRingCat.of H ↦
    f ((Scheme.ΓSpecIso (.of k)).inv c))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k H)))
  change (Scheme.ΓSpecIso (.of H)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap k H))).appTop
        ((Scheme.ΓSpecIso (.of k)).inv c)) =
      algebraMap k H ((Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv c)) at hn
  simpa only [Iso.inv_hom_id_apply] using hn

/-- A descended coordinate is the same scalar in the coordinate ring. -/
theorem coordinate_eq_scalar_of_desc {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [Algebra k H] (X : Scheme.{u}) [IsIntegral X]
    (b : X ⟶ Spec (.of k)) [UniversallyClosed b]
    (q : Spec (.of H) ⟶ X)
    (hq : q ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k H)))
    (a : H) (f : X ⟶ Spec (.of (Polynomial k)))
    (hfac : q ≫ f = WholeStabilizerDescent.coordinateMap (k := k) a) :
    ∃ c : k, algebraMap k H c = a := by
  let t : Γ(X, ⊤) := f.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X)
  obtain ⟨c, hc⟩ := scalar_pullback X b q hq t
  have he := congrArg (fun e : Spec (.of H) ⟶ Spec (.of (Polynomial k)) ↦
    (Scheme.ΓSpecIso (.of H)).hom
      (e.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X))) hfac
  rw [Scheme.Hom.comp_appTop] at he
  have hx := congrArg (fun F : Γ(Spec (.of (Polynomial k)), ⊤) ⟶ CommRingCat.of H ↦
    F ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.aeval a).toRingHom))
  change (Scheme.ΓSpecIso (.of H)).hom
      ((WholeStabilizerDescent.coordinateMap (k := k) a).appTop
        ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X)) =
    Polynomial.aeval a ((Scheme.ΓSpecIso (.of (Polynomial k))).hom
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X)) at hx
  rw [Iso.inv_hom_id_apply, Polynomial.aeval_X] at hx
  exact ⟨c, hc.symm.trans (he.trans hx)⟩

open WithConv TauCeti TauCeti.Comodule

section Orbit
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The orbit immersion is closed when the projective orbit map has closed range. -/
theorem orbit_closedImmersion (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm))) :
    IsClosedImmersion (projectiveOrbitι (H := G) m hm) := by
  apply IsClosedImmersion.of_isPreimmersion
  simpa only [range_projectiveOrbitι] using hclosed

/-- Properness of the same structural morphism, with no supplied properness certificate. -/
theorem orbit_proper (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm))) :
    IsProper (projectiveOrbitToSpec (H := G) m hm) := by
  letI := orbit_closedImmersion G m hm hclosed
  rw [projectiveOrbitToSpec_def]
  infer_instance

/-- Integrality is derived on the same orbit from reduced irreducible ambient G. -/
theorem orbit_integral [_root_.IsReduced G] [IrreducibleSpace (PrimeSpectrum G)]
    (m : M) (hm : Module.IsUnimodular k m) :
    IsIntegral (projectiveOrbitScheme (H := G) m hm) := by
  letI : IrreducibleSpace (Spec (.of G)) := by
    change IrreducibleSpace (PrimeSpectrum G)
    infer_instance
  let q := toProjectiveOrbit (H := G) m hm
  letI : IrreducibleSpace (projectiveOrbitScheme (H := G) m hm) :=
    Function.Surjective.irreducibleSpace q.continuous q.surjective
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A descended coordinate on the closed orbit is scalar in G. -/
theorem orbit_coordinate_eq_scalar [_root_.IsReduced G]
    [IrreducibleSpace (PrimeSpectrum G)] (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (a : G) (f : projectiveOrbitScheme (H := G) m hm ⟶ Spec (.of (Polynomial k)))
    (hfac : toProjectiveOrbit (H := G) m hm ≫ f =
      WholeStabilizerDescent.coordinateMap (k := k) a) :
    ∃ c : k, algebraMap k G c = a := by
  letI := orbit_proper G m hm hclosed
  letI := orbit_integral G m hm
  exact coordinate_eq_scalar_of_desc (projectiveOrbitScheme (H := G) m hm)
    (projectiveOrbitToSpec (H := G) m hm) (toProjectiveOrbit (H := G) m hm)
    (toProjectiveOrbit_projectiveOrbitToSpec m hm) a f hfac

open FiniteOrbitCoefficients in
/-- The powered conjugation coefficients are eventually scalar in the coordinate algebra of the group.
The same whole line stabilizer, orbit, coefficient and exponent are retained. -/
theorem orbitCoefficient_exists_eventually_scalar [CharP k 2] [_root_.IsReduced G]
    [IrreducibleSpace (PrimeSpectrum G)] (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := G) m hm)))
    (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z).Finite)
    (a : G) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ c : k, algebraMap k G c =
      (orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj
        ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z hfin a).coeff j ^ (2 ^ n) := by
  obtain ⟨N, hN⟩ := WholeStabilizerDescent.orbitCoefficient_exists_eventually_descends
    G m hm z hfin a j
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨f, hfac, _hbase⟩ := hN n hn
  exact orbit_coordinate_eq_scalar G m hm hclosed _ f hfac

end Orbit
end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ClosedOrbitConstancy
