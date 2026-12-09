import LocalDensityMass.Lattice.StandardMonomialBasis
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.LocalizedStandardRepresentatives

/-! Same principal base/entire preimage localization has a standard-monomial Basis/Free/Flat with the exact coordinate-map scalar action.
The scheme basic-open/whole-preimage Gamma flatness transition is separate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalizedStandardBasis
open PolynomialLeadingExponents LocalizedPolynomialCoordinates
variable (B : Type*) [CommRing B] [IsDomain B]
  (R : Type*) [CommRing R] [Algebra B R]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]

/-- Full prior witnesses and an whole-localization standard-monomial basis. -/
def HasLocalizedBasis : Prop :=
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
        (∀ z : Localization.Away (algebraMap B R a), ∃! q : MvPolynomial g (Localization.Away a),
          eval B R a (fun e : g => e.val) q = z ∧
          UnitLeadingNormalForms.Standard (PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))) q) ∧
        letI : Algebra (Localization.Away a) (Localization.Away (algebraMap B R a)) :=
          (coordinateMap B R a).toRingHom.toAlgebra
        IsScalarTower B (Localization.Away a) (Localization.Away (algebraMap B R a)) ∧
        ∃ b : Module.Basis ↥((PolynomialLeadingExponents.degrees
            (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val)))ᶜ)
          (Localization.Away a) (Localization.Away (algebraMap B R a)),
          (∀ d, b d = eval B R a (fun e : g => e.val) (MvPolynomial.monomial d.val 1)) ∧
          Module.Free (Localization.Away a) (Localization.Away (algebraMap B R a)) ∧
          Module.Flat (Localization.Away a) (Localization.Away (algebraMap B R a))

/-- Noetherian finite type constructs the entire old localized algebra's Basis/Free/Flat. -/
theorem own_basis [IsNoetherianRing B] [Algebra.FiniteType B R] : HasLocalizedBasis B R F := by
  classical
  obtain ⟨g,o,hdata⟩ := LocalizedStandardRepresentatives.own_representatives B R F
  letI := o
  obtain ⟨hg,hbase,s,p,a,ha,hAnn,hsinj,hrinj,hscalar,hpoly,hp,hgen,hcoverF,hc,hi,
    Q,hQ,hcoverLocal,hkernel,hind,hnormal,hsurj,hrep⟩ := hdata
  let S := Localization.Away a
  let T := Localization.Away (algebraMap B R a)
  letI : Algebra S T := (coordinateMap B R a).toRingHom.toAlgebra
  have hTower : IsScalarTower B S T := IsScalarTower.of_algebraMap_eq (fun z =>
    (coordinateMap_coefficient B R a z).symm)
  let U := PolynomialLeadingExponents.degrees (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val))
  let f : MvPolynomial g S →ₐ[S] T :=
    { __ := eval B R a (fun e : g => e.val)
      commutes' := fun z => eval_C B R a (fun e : g => e.val) z }
  have hrepr : ∀ z : T, ∃ q : MvPolynomial g S,
      f q = z ∧ UnitLeadingNormalForms.Standard U q := by
    intro z
    obtain ⟨q,hq,_⟩ := hrep z
    exact ⟨q,hq⟩
  obtain ⟨b,hb⟩ := StandardMonomialBasis.basis U f hind hrepr
  letI := Module.Free.of_basis b
  refine ⟨g,o,hg,hbase,s,p,a,ha,hAnn,hsinj,hrinj,hscalar,hpoly,hp,hgen,hcoverF,hc,hi,
    Q,hQ,hcoverLocal,hkernel,hind,hnormal,hsurj,hrep,hTower,b,hb,inferInstance,Module.Flat.of_free⟩
end LocalDensityMass.LocalizedStandardBasis
