import LocalDensityMass.Foundations.LatticeTheory.UnitLeadingNormalForms
import LocalDensityMass.Foundations.GroupSchemes.SpreadLeadingRelations

/-! Unit reduction and receiving polynomial surjectivity on the entire
localization, with unique standard representatives over the same base. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalizedStandardRepresentatives
open PolynomialLeadingExponents LocalizedPolynomialCoordinates
variable (B : Type*) [CommRing B] [IsDomain B]
  (R : Type*) [CommRing R] [Algebra B R]
  {σ : Type*}

omit [IsDomain B] in
/-- Entire old polynomial coordinate evaluation survives the principal localization. -/
theorem base_evaluation (a : B) (v : σ → R) (p : MvPolynomial σ B) :
    eval B R a v (MvPolynomial.map (algebraMap B (Localization.Away a)) p) =
      algebraMap R (Localization.Away (algebraMap B R a)) (MvPolynomial.aeval v p) := by
  induction p using MvPolynomial.induction_on with
  | C b =>
      simp only [MvPolynomial.map_C,eval_C,coordinateMap_coefficient,MvPolynomial.aeval_C]
      exact IsScalarTower.algebraMap_apply B R _ b
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,MvPolynomial.map_X,hp,eval_X,MvPolynomial.aeval_X]

omit [IsDomain B] in
/-- All fractions of the entire old coordinate algebra have receiving polynomial preimages. -/
theorem evaluation_surjective (a : B) (v : σ → R)
    (hv : Function.Surjective (MvPolynomial.aeval v : MvPolynomial σ B →ₐ[B] R)) :
    Function.Surjective (eval B R a v) := by
  intro z
  let S := Localization.Away a
  let T := Localization.Away (algebraMap B R a)
  let α := algebraMap R T (algebraMap B R a)
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap B R a)) z
  obtain ⟨n,hn⟩ := s.property
  obtain ⟨p,hp⟩ := hv r
  let u : S := IsLocalization.Away.invSelf a
  have hu : coordinateMap B R a u * α = 1 := by
    have hh := congrArg (coordinateMap B R a) (IsLocalization.Away.mul_invSelf (S := S) a)
    rw [map_mul,map_one,coordinateMap_coefficient,IsScalarTower.algebraMap_apply B R T] at hh
    simpa only [u,α,mul_comm] using hh
  refine ⟨MvPolynomial.C (u ^ n) * MvPolynomial.map (algebraMap B S) p,?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := T) (algebraMap B R a)).pow n).mul_left_inj.mp
  calc
    eval B R a v (MvPolynomial.C (u ^ n) * MvPolynomial.map (algebraMap B S) p) * α ^ n =
        (coordinateMap B R a u ^ n * α ^ n) * algebraMap R T r := by
          rw [map_mul,eval_C,map_pow,base_evaluation,hp]
          ring
    _ = algebraMap R T r := by rw [← mul_pow,hu,one_pow,one_mul]
    _ = IsLocalization.mk' T r s * α ^ n := by
      symm
      simpa only [← hn,map_pow,α] using IsLocalization.mk'_spec T r s

variable (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]

/-- Transparent localized presentation, all prior witnesses, and unique standard representatives. -/
def HasStandardRepresentatives : Prop :=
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
        (∀ q : MvPolynomial g (Localization.Away a),
          (∀ d ∈ q.support, d ∉ PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))) →
          eval B R a (fun e : g => e.val) q = 0 → q = 0) ∧
        (∀ q : MvPolynomial g (Localization.Away a), ∃! r,
          eval B R a (fun e : g => e.val) r = eval B R a (fun e : g => e.val) q ∧
          UnitLeadingNormalForms.Standard (PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))) r) ∧
        Function.Surjective (eval B R a (fun e : g => e.val)) ∧
        ∀ z : Localization.Away (algebraMap B R a), ∃! q : MvPolynomial g (Localization.Away a),
          eval B R a (fun e : g => e.val) q = z ∧
          UnitLeadingNormalForms.Standard (PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))) q


/-- The localized relations construct whole-algebra standard spanning. -/
theorem own_representatives [IsNoetherianRing B] [Algebra.FiniteType B R] :
    HasStandardRepresentatives B R F := by
  classical
  obtain ⟨g,o,hdata⟩ := SpreadLeadingRelations.own_spread B R F
  letI := o
  obtain ⟨hg,hbase,s,p,a,ha,hAnn,hsinj,hrinj,hscalar,hpoly,hp,hgen,hcoverF,hc,hi,
    Q,hQ,hcoverLocal,hkernel,hind⟩ := hdata
  let U := PolynomialLeadingExponents.degrees (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))
  let f := eval B R a (fun e : g => e.val)
  have hunit : ∀ e : s, IsUnit ((Q e).coeff (ofLex (leading (Q e)))) ∧ f (Q e) = 0 := by
    intro e
    refine ⟨?_,(hQ e).2.2.2.2⟩
    simpa [(hQ e).2.2.1] using (hQ e).2.2.2.1
  have hcover : ∀ d ∈ U, ∃ e : s, ofLex (leading (Q e)) ≤ d := by
    intro d hd
    obtain ⟨q,hq,hnq,hlq⟩ := hd
    obtain ⟨e,he⟩ := hcoverF q hq hnq
    exact ⟨e,by simpa [(hQ e).2.2.1,hlq] using he⟩
  have hnormal : ∀ q : MvPolynomial g (Localization.Away a), ∃! r,
      f r = f q ∧ UnitLeadingNormalForms.Standard U r := by
    intro q
    obtain ⟨r,hr,hstd⟩ := UnitLeadingNormalForms.normal_form U f Q hunit hcover q
    refine ⟨r,⟨hr,hstd⟩,?_⟩
    intro w hw
    exact UnitLeadingNormalForms.unique U f hind hw.2 hstd (hw.1.trans hr.symm)
  have hsurj := evaluation_surjective B R a (fun e : g => e.val) hg
  refine ⟨g,o,hg,hbase,s,p,a,ha,hAnn,hsinj,hrinj,hscalar,hpoly,hp,hgen,hcoverF,hc,hi,
    Q,hQ,hcoverLocal,hkernel,hind,hnormal,hsurj,?_⟩
  intro z
  obtain ⟨q,hq⟩ := hsurj z
  obtain ⟨r,hr,_⟩ := hnormal q
  refine ⟨r,⟨hr.1.trans hq,hr.2⟩,?_⟩
  intro w hw
  exact UnitLeadingNormalForms.unique U f hind hw.2 hr.2 (hw.1.trans (hr.1.trans hq).symm)
end LocalDensityMass.LocalizedStandardRepresentatives
