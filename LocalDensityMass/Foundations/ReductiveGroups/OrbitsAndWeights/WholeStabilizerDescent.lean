import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Fibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.LineFibers
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.FiniteOrbitCoefficients

/-! # Descent through the same whole line stabilizer

The affine kernel pair acquires its common base algebra from the orbit structural triangle.
Thus invariance on all value algebras equalizes arbitrary scheme maps, including maps not
initially presented over k. The projective-orbit fiber criterion identifies the
relation with the same whole line stabilizer. No reducedness of that stabilizer is used.

The reduced finite-type ambient group makes the orbit map flat, affine and surjective.
Fpqc effective descent returns a morphism on this same projective orbit, with both
triangles. This descent applies to each powered conjugation coefficient when the stabilizer
conjugation orbit is finite.
The generic descent lemmas have no characteristic or field premise. Only the powered conjugation coefficient criterion endpoint
needs closed k of characteristic two.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WholeStabilizerDescent
universe u

section Descent
variable {k H : Type u} [CommRing k] [CommRing H] [Algebra k H]

/-- The regular function as a map to the affine line. -/
def coordinateMap (a : H) : Spec (.of H) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom)

/-- The affine-line coordinate map is over the base. -/
theorem coordinateMap_over (a : H) :
    coordinateMap (k := k) a ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k H)) := by
  rw [coordinateMap, ← Spec.map_comp]
  congr 1
  ext x
  exact (Polynomial.aeval a).commutes x

/-- Equality of evaluations gives equality of the full affine-line morphisms. -/
theorem coordinateMap_comp_eq_of_eval_eq {A : Type u} [CommRing A] [Algebra k A]
    (r s : H →ₐ[k] A) (a : H) (ha : r a = s a) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ coordinateMap (k := k) a =
      Spec.map (CommRingCat.ofHom s.toRingHom) ≫ coordinateMap (k := k) a := by
  have he : r.comp (Polynomial.aeval a) = s.comp (Polynomial.aeval a) := by
    rw [← Polynomial.aeval_algHom, ← Polynomial.aeval_algHom, ha]
  rw [coordinateMap, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun t : Polynomial k →ₐ[k] A ↦
    Spec.map (CommRingCat.ofHom t.toRingHom)) he

/-- Arbitrary kernel-pair maps acquire a common base algebra from the orbit triangle. -/
theorem equalizes_of_algebra_tests {Y T : Scheme.{u}} (q : Spec (.of H) ⟶ Y)
    [IsAffineHom q] (b : Y ⟶ Spec (.of k))
    (hq : q ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k H)))
    (e : Spec (.of H) ⟶ T)
    (htest : ∀ (A : Type u) [CommRing A] [Algebra k A] (r s : H →ₐ[k] A),
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ q =
        Spec.map (CommRingCat.ofHom s.toRingHom) ≫ q →
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ e =
        Spec.map (CommRingCat.ofHom s.toRingHom) ≫ e) :
    ∀ {Z : Scheme.{u}} (f g : Z ⟶ Spec (.of H)), f ≫ q = g ≫ q → f ≫ e = g ≫ e := by
  let P := pullback q q
  haveI : IsAffine P := inferInstance
  let f : Spec Γ(P, ⊤) ⟶ Spec (.of H) := P.isoSpec.inv ≫ pullback.fst q q
  let g : Spec Γ(P, ⊤) ⟶ Spec (.of H) := P.isoSpec.inv ≫ pullback.snd q q
  let r : H →+* Γ(P, ⊤) := (Spec.preimage f).hom
  let s : H →+* Γ(P, ⊤) := (Spec.preimage g).hom
  have hr : Spec.map (CommRingCat.ofHom r) = f := Spec.map_preimage f
  have hs : Spec.map (CommRingCat.ofHom s) = g := Spec.map_preimage g
  have hfg : f ≫ q = g ≫ q := by simp only [f, g, Category.assoc, pullback.condition]
  have hbase : r.comp (algebraMap k H) = s.comp (algebraMap k H) := by
    change (CommRingCat.ofHom (r.comp (algebraMap k H))).hom =
      (CommRingCat.ofHom (s.comp (algebraMap k H))).hom
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom r) =
      Spec.map (CommRingCat.ofHom (algebraMap k H) ≫ CommRingCat.ofHom s)
    rw [Spec.map_comp, Spec.map_comp, hr, hs, ← hq, ← Category.assoc, ← Category.assoc, hfg]
  letI : Algebra k Γ(P, ⊤) := (r.comp (algebraMap k H)).toAlgebra
  let ra : H →ₐ[k] Γ(P, ⊤) := { r with commutes' := fun _ ↦ rfl }
  let sa : H →ₐ[k] Γ(P, ⊤) := { s with commutes' := fun x ↦ (congrArg (fun t : k →+* Γ(P, ⊤) ↦ t x) hbase).symm }
  have hfe : f ≫ e = g ≫ e := by
    have ht := htest Γ(P, ⊤) ra sa
    change Spec.map (CommRingCat.ofHom r) ≫ q = Spec.map (CommRingCat.ofHom s) ≫ q →
      Spec.map (CommRingCat.ofHom r) ≫ e = Spec.map (CommRingCat.ofHom s) ≫ e at ht
    rw [hr, hs] at ht
    exact ht hfg
  have hp : pullback.fst q q ≫ e = pullback.snd q q ≫ e := by
    apply (cancel_epi P.isoSpec.inv).mp
    exact hfe
  intro Z f' g' hfg'
  have ht := congrArg (fun t ↦ pullback.lift f' g' hfg' ≫ t) hp
  simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using ht

/-- Descent of the same regular function, with its base triangle. -/
theorem exists_desc_of_algebra_tests {Y : Scheme.{u}} (q : Spec (.of H) ⟶ Y)
    [IsAffineHom q] [EffectiveEpi q] (b : Y ⟶ Spec (.of k))
    (hq : q ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k H))) (a : H)
    (htest : ∀ (A : Type u) [CommRing A] [Algebra k A] (r s : H →ₐ[k] A),
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ q =
        Spec.map (CommRingCat.ofHom s.toRingHom) ≫ q →
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ coordinateMap (k := k) a =
        Spec.map (CommRingCat.ofHom s.toRingHom) ≫ coordinateMap (k := k) a) :
    ∃ f : Y ⟶ Spec (.of (Polynomial k)), q ≫ f = coordinateMap (k := k) a ∧
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = b := by
  have he : ∀ {Z : Scheme.{u}} (f g : Z ⟶ Spec (.of H)), f ≫ q = g ≫ q →
      f ≫ coordinateMap (k := k) a = g ≫ coordinateMap (k := k) a :=
    fun f g h ↦ equalizes_of_algebra_tests q b hq (coordinateMap (k := k) a) htest f g h
  refine ⟨EffectiveEpi.desc q (coordinateMap (k := k) a) he, EffectiveEpi.fac q _ he, ?_⟩
  apply (cancel_epi q).mp
  rw [← Category.assoc, EffectiveEpi.fac, coordinateMap_over, hq]

end Descent

open WithConv TauCeti TauCeti.Comodule TauCeti.HopfIdeal

section Orbit
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k G M] [Module.Finite k M]

/-- The same projective-orbit fiber is right translation by the whole line stabilizer,
over every value algebra, including nonreduced algebras. -/
theorem orbit_eq_iff_diff_mem_stabilizer (m : M) (hm : Module.IsUnimodular k m)
    (A : Type u) [CommRing A] [Algebra k A] (g h : WithConv (G →ₐ[k] A)) :
    Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm =
        Spec.map (CommRingCat.ofHom h.ofConv.toRingHom) ≫ toProjectiveOrbit (H := G) m hm ↔
      g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj
        ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k A) := by
  have hstab (d : WithConv (G →ₐ[k] A)) :
      d ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj
          ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k A) ↔
        ((k ∙ m).baseChange A).map (Comodule.endOfPoint M d.ofConv) = (k ∙ m).baseChange A := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    have hker : (∀ x : G, x ∈ (k ∙ m).stabilizerHopfIdeal G → d.ofConv x = 0) ↔
        ((k ∙ m).stabilizerHopfIdeal G).toIdeal ≤ RingHom.ker d.ofConv :=
      ⟨fun hx _ hy ↦ hx _ hy, fun hx _ hy ↦ hx hy⟩
    exact hker.trans ((k ∙ m).stabilizerHopfIdeal_le_ker_iff d)
  have hc := ((k ∙ m).stabilizerHopfIdeal G).coset_eq_iff_exists_units_matrixCoefficient
    m hm (CommAlgCat.of k A) hstab g h
  have he := projectiveOrbitMap_SpecMap_eq_iff_exists_units_matrixCoefficient m hm
    g.ofConv h.ofConv
  rw [← toProjectiveOrbit_projectiveOrbitι, ← Category.assoc, ← Category.assoc, cancel_mono] at he
  exact he.trans (hc.symm.trans QuotientGroup.eq)

/-- A whole-stabilizer invariant coordinate descends to the same orbit with both triangles.
Ambient reducedness is used for flatness. The line stabilizer stays whole. -/
theorem exists_desc_of_whole_rightInvariant [_root_.IsReduced G]
    (m : M) (hm : Module.IsUnimodular k m) (a : G)
    (hinv : ∀ (A : Type u) [CommRing A] [Algebra k A] (g d : WithConv (G →ₐ[k] A)),
      d ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj
        ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k A) →
      (g * d).ofConv a = g.ofConv a) :
    ∃ f : projectiveOrbitScheme (H := G) m hm ⟶ Spec (.of (Polynomial k)),
      toProjectiveOrbit (H := G) m hm ≫ f = coordinateMap (k := k) a ∧
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
        projectiveOrbitToSpec (H := G) m hm := by
  apply exists_desc_of_algebra_tests (toProjectiveOrbit (H := G) m hm)
    (projectiveOrbitToSpec (H := G) m hm) (toProjectiveOrbit_projectiveOrbitToSpec m hm) a
  intro A _ _ r s hrs
  have hd := (orbit_eq_iff_diff_mem_stabilizer G m hm A (toConv r) (toConv s)).mp hrs
  have he := hinv A (toConv r) ((toConv r)⁻¹ * toConv s) hd
  have ha : r a = s a := by
    simpa only [mul_inv_cancel_left, ofConv_toConv] using he.symm
  exact coordinateMap_comp_eq_of_eval_eq r s a ha

open FiniteOrbitCoefficients in
/-- Every powered coefficient from powered conjugation coefficient criterion eventually descends through the full
line stabilizer to the orbit. No caller fiber or base-compatibility certificate. -/
theorem orbitCoefficient_exists_eventually_descends [CharP k 2] [_root_.IsReduced G]
    (m : M) (hm : Module.IsUnimodular k m) (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit (CommHopfAlgCat.quotientPointsSubgroup G.obj
      ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z).Finite)
    (a : G) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ f : projectiveOrbitScheme (H := G) m hm ⟶ Spec (.of (Polynomial k)),
        toProjectiveOrbit (H := G) m hm ≫ f =
          coordinateMap (k := k)
            ((orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj
              ((k ∙ m).stabilizerHopfIdeal G) (CommAlgCat.of k k)) z hfin a).coeff j ^ (2 ^ n)) ∧
        f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
          projectiveOrbitToSpec (H := G) m hm := by
  obtain ⟨N, hN⟩ := orbitCoefficient_exists_eventually_whole_rightInvariant.{u, u}
    G ((k ∙ m).stabilizerHopfIdeal G) z hfin a j
  exact ⟨N, fun n hn ↦ exists_desc_of_whole_rightInvariant G m hm _ (hN n hn)⟩

end Orbit
end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.WholeStabilizerDescent
