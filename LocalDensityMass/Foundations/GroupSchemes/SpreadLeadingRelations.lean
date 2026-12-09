import LocalDensityMass.Foundations.AffineGeometry.Coordinates.LocalizedPolynomialCoordinates
import LocalDensityMass.Foundations.GroupSchemes.GenericLeadingRelations

/-! ONE denominator combines the whole generic-kernel annihilator with
all selected relation coefficients and leading inverses. True localized
relations and full standard-polynomial independence retain same preimage algebra. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SpreadLeadingRelations
open PolynomialLeadingExponents LocalizedPolynomialCoordinates
variable (B : Type*) [CommRing B] [IsDomain B]
  (R : Type*) [CommRing R] [Algebra B R]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]
  {σ : Type*} [LinearOrder σ]

/-- The same faithful scalar polynomial map retains entire support and leading exponent. -/
theorem leading_map (a : B) (ha : a ≠ 0) (q : MvPolynomial σ (Localization.Away a)) :
    leading (MvPolynomial.map (scalarMap B F a ha).toRingHom q) = leading q := by
  classical
  simp only [leading,MvPolynomial.support_map_of_injective q (scalarMap_injective B F a ha)]

/-- A selected true generic relation lifts with its leading coefficient invertible. -/
theorem lift_unit_relation (a : B) (ha : a ≠ 0) (v : σ → R)
    (hAnn : ∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0)
    (p : MvPolynomial σ F) (hp : p ≠ 0)
    (hrel : GenericPolynomialRelations.genericEval B R F v p = 0)
    (hc : ∀ d, ∃ b : B, algebraMap B F b = a • p.coeff d)
    (hi : ∃ b : B, algebraMap B F b = a • (p.coeff (ofLex (leading p)))⁻¹) :
    ∃ q : MvPolynomial σ (Localization.Away a),
      MvPolynomial.map (scalarMap B F a ha).toRingHom q = p ∧
      q ≠ 0 ∧ leading q = leading p ∧
      IsUnit (q.coeff (ofLex (leading q))) ∧ eval B R a v q = 0 := by
  classical
  obtain ⟨q,hq⟩ := polynomial_lift B F a ha p hc
  have hl : leading q = leading p := by rw [← hq,leading_map]
  have hn : q ≠ 0 := by intro hz; exact hp (by rw [← hq,hz,map_zero])
  obtain ⟨w,hw⟩ := coefficient_lift B F a ha _ hi
  have hunit : IsUnit (q.coeff (ofLex (leading q))) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨w,?_⟩
    apply scalarMap_injective B F a ha
    have hcq : scalarMap B F a ha (q.coeff (ofLex (leading q))) =
        p.coeff (ofLex (leading q)) := by
      have hh := MvPolynomial.coeff_map (scalarMap B F a ha).toRingHom q (ofLex (leading q))
      rw [hq] at hh
      exact hh.symm
    rw [map_mul,map_one,hw,hcq,hl]
    exact mul_inv_cancel₀ (leading_coeff_ne_zero hp)
  refine ⟨q,hq,hn,hl,hunit,?_⟩
  apply UniformGenericTorsion.localizedMap_injective B F R a ha hAnn
  rw [map_zero,evaluation_square,hq,hrel]

omit [IsDomain B] [LinearOrder σ] in
/-- Entire localized polynomial relation kernel agrees with the same generic test. -/
theorem kernel_iff (a : B) (ha : a ≠ 0) (v : σ → R)
    (hAnn : ∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0)
    (q : MvPolynomial σ (Localization.Away a)) :
    eval B R a v q = 0 ↔
      GenericPolynomialRelations.genericEval B R F v
        (MvPolynomial.map (scalarMap B F a ha).toRingHom q) = 0 := by
  constructor
  · intro hq
    rw [← evaluation_square,hq,map_zero]
  · intro hq
    apply UniformGenericTorsion.localizedMap_injective B F R a ha hAnn
    rw [map_zero,evaluation_square,hq]

/-- Standard polynomials over the localized base have no entire old evaluation kernel. -/
theorem standard_independent (a : B) (ha : a ≠ 0) (v : σ → R)
    (q : MvPolynomial σ (Localization.Away a))
    (hq : ∀ d ∈ q.support, d ∉ PolynomialLeadingExponents.degrees
      (GenericPolynomialRelations.genericKernel B R F v))
    (he : eval B R a v q = 0) : q = 0 := by
  have hmap : GenericPolynomialRelations.genericEval B R F v
      (MvPolynomial.map (scalarMap B F a ha).toRingHom q) = 0 := by
    rw [← evaluation_square,he,map_zero]
  have hstd : GenericLeadingRelations.Standard (GenericPolynomialRelations.genericKernel B R F v)
      (MvPolynomial.map (scalarMap B F a ha).toRingHom q) := by
    intro d hd
    rw [MvPolynomial.support_map_of_injective q (scalarMap_injective B F a ha)] at hd
    exact hq d hd
  have hz := GenericLeadingRelations.standard_relation_zero
    (GenericPolynomialRelations.genericKernel B R F v) _ hmap hstd
  apply MvPolynomial.map_injective _ (scalarMap_injective B F a ha)
  simpa only [map_zero] using hz

/-- Exact public statement: common localization/true selected relations/full squares/independence. -/
def HasSpreadRelations : Prop :=
  ∃ g : Finset R, ∃ o : LinearOrder g,
    letI := o
    Function.Surjective (MvPolynomial.aeval (fun e : g => e.val) : MvPolynomial g B →ₐ[B] R) ∧
    (∀ q : MvPolynomial g B,
      GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) (MvPolynomial.map (algebraMap B F) q) =
        FlatClosure.genericMap B F R (MvPolynomial.aeval (fun e : g => e.val) q)) ∧
    ∃ s : Finset (g →₀ ℕ), ∃ p : s → MvPolynomial g F, ∃ a : B, ∃ ha : a ≠ 0,
      (∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0) ∧
      Function.Injective (scalarMap B F a ha) ∧
      Function.Injective (UniformGenericTorsion.localizedMap B F R a ha) ∧
      (∀ z : Localization.Away a,
        UniformGenericTorsion.localizedMap B F R a ha (coordinateMap B R a z) =
          algebraMap F (F ⊗[B] R) (scalarMap B F a ha z)) ∧
      (∀ q : MvPolynomial g (Localization.Away a),
        UniformGenericTorsion.localizedMap B F R a ha (eval B R a (fun e : g => e.val) q) =
          GenericPolynomialRelations.genericEval B R F (fun e : g => e.val)
            (MvPolynomial.map (scalarMap B F a ha).toRingHom q)) ∧
      (∀ e : s, GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) (p e) = 0 ∧
        p e ≠ 0 ∧ ofLex (leading (p e)) = e.val) ∧
      Ideal.span (Set.range p) = GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val) ∧
      (∀ q, GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) q = 0 → q ≠ 0 →
        ∃ e : s, e.val ≤ ofLex (leading q)) ∧
      (∀ e : s, ∀ d, ∃ b : B, algebraMap B F b = a • (p e).coeff d) ∧
      (∀ e : s, ∃ b : B, algebraMap B F b = a • ((p e).coeff e.val)⁻¹) ∧
      ∃ Q : s → MvPolynomial g (Localization.Away a),
        (∀ e : s, MvPolynomial.map (scalarMap B F a ha).toRingHom (Q e) = p e ∧
          Q e ≠ 0 ∧ ofLex (leading (Q e)) = e.val ∧
          IsUnit ((Q e).coeff e.val) ∧ eval B R a (fun e : g => e.val) (Q e) = 0) ∧
        (∀ q : MvPolynomial g (Localization.Away a), eval B R a (fun e : g => e.val) q = 0 →
          q ≠ 0 → ∃ e : s, e.val ≤ ofLex (leading q)) ∧
        (∀ q : MvPolynomial g (Localization.Away a), eval B R a (fun e : g => e.val) q = 0 ↔
          GenericPolynomialRelations.genericEval B R F (fun e : g => e.val)
            (MvPolynomial.map (scalarMap B F a ha).toRingHom q) = 0) ∧
        ∀ q : MvPolynomial g (Localization.Away a),
          (∀ d ∈ q.support, d ∉ PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))) →
          eval B R a (fun e : g => e.val) q = 0 → q = 0

/-- Noetherian finite type constructs every common denominator/whole embedding/true localized relation. -/
theorem own_spread [IsNoetherianRing B] [Algebra.FiniteType B R] : HasSpreadRelations B R F := by
  classical
  obtain ⟨g,o,hgdata⟩ := GenericLeadingRelations.own_presentation B R F
  letI := o
  obtain ⟨hg,hbase,s,p,a,ha,hp,hc,hi,hspan,_,hstep⟩ := hgdata
  obtain ⟨b,hb,hAnn,_⟩ := UniformGenericTorsion.finiteType_denominator B F R
  let t := b*a
  have ht : t ≠ 0 := mul_ne_zero hb ha
  have htAnn : ∀ r : R, FlatClosure.genericMap B F R r = 0 → t • r = 0 := by
    intro r hr
    change (b*a) • r = 0
    rw [mul_comm b a,mul_smul,hAnn r hr,smul_zero]
  have hcoeff : ∀ e : s, ∀ d, ∃ r : B, algebraMap B F r = t • (p e).coeff d := by
    intro e d
    obtain ⟨r,hr⟩ := hc e d
    refine ⟨b*r,?_⟩
    rw [map_mul,hr]
    simp only [t,Algebra.smul_def,map_mul,mul_assoc]
  have hinv : ∀ e : s, ∃ r : B, algebraMap B F r = t • ((p e).coeff e.val)⁻¹ := by
    intro e
    obtain ⟨r,hr⟩ := hi e
    refine ⟨b*r,?_⟩
    rw [map_mul,hr]
    simp only [t,Algebra.smul_def,map_mul,mul_assoc]
  have hQ : ∀ e : s, ∃ q : MvPolynomial g (Localization.Away t),
      MvPolynomial.map (scalarMap B F t ht).toRingHom q = p e ∧
      q ≠ 0 ∧ leading q = leading (p e) ∧
      IsUnit (q.coeff (ofLex (leading q))) ∧ eval B R t (fun e : g => e.val) q = 0 := by
    intro e
    apply lift_unit_relation B R F t ht _ htAnn _ (hp e).2.1 (hp e).1 (hcoeff e)
    simpa [(hp e).2.2] using hinv e
  choose Q hmap hn hl hu heval using hQ
  refine ⟨g,o,hg,hbase,s,p,t,ht,htAnn,scalarMap_injective B F t ht,
    UniformGenericTorsion.localizedMap_injective B F R t ht htAnn,
    scalar_square B F R t ht,evaluation_square B F R t ht _,hp,hspan,?_,hcoeff,hinv,
    Q,?_,?_,kernel_iff B R F t ht _ htAnn,standard_independent B R F t ht _⟩
  · intro q hq hnq
    obtain ⟨e,he,_⟩ := hstep q hq hnq
    exact ⟨e,he⟩
  · intro e
    have hlead : ofLex (leading (Q e)) = e.val := by rw [hl e,(hp e).2.2]
    exact ⟨hmap e,hn e,hlead,by simpa [hlead] using hu e,heval e⟩
  · intro q hq hnq
    have hgeneric := (kernel_iff B R F t ht _ htAnn q).mp hq
    have hne : MvPolynomial.map (scalarMap B F t ht).toRingHom q ≠ 0 := by
      intro hz
      apply hnq
      apply MvPolynomial.map_injective _ (scalarMap_injective B F t ht)
      simpa only [map_zero] using hz
    obtain ⟨e,he,_⟩ := hstep _ hgeneric hne
    exact ⟨e,by simpa only [leading_map] using he⟩
end LocalDensityMass.SpreadLeadingRelations
