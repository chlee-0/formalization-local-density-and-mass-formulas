import LocalDensityMass.Geometry.Smoothening.TauCetiHopfNormal
import LocalDensityMass.Foundations.AffineGeometry.Points.RightInvariantAffinePointCriterion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic

/-! Right invariants and fixed coinvariants.
All coordinate maps and algebras are captured before parents. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiCoinvariants
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
variable [IsAffine N.left] [IsAffine G.left] [GrpObj N] [GrpObj G]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]

/-- The same normal whole ideal and its literal right-invariant carrier. -/
def Coinvariants : Prop :=
  TauCetiHopfNormal.WholeNormal j ∧
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  let originalIdeal := RingHom.ker originalPullback
  let originalInvariants := RightInvariantAffine.invariants j
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ I.IsNormal ∧
    (∀ a, a ∈ originalInvariants ↔ a ∈ I.coinvariants)

/-- Whole point ranges and exact evaluation identify both invariant conditions. -/
theorem coinvariants
    (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
      (GroupSchemeKernel.pointHom j X).range.Normal) : Coinvariants j := by
  have oldNormal := TauCetiHopfNormal.wholeNormal j hN
  refine ⟨oldNormal, ?_⟩
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  let originalIdeal := RingHom.ker originalPullback
  let originalInvariants := RightInvariantAffine.invariants j
  have oldCriterion (a : NaiveOrthogonal.globalRing G) :=
    RightInvariantAffinePointCriterion.mem_invariants_iff j a
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨I, hI, hn⟩ := oldNormal.2
  obtain ⟨p, hsurj, hp, hrange⟩ := TauCetiHopfNormal.wholeRange j
  have hpRing : p.toAlgHom.toRingHom = originalPullback := hp
  let H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)
  have hmem (a : NaiveOrthogonal.globalRing G) : a ∈ I.toIdeal ↔ p a = 0 := by
    rw [hI]
    change originalPullback a = 0 ↔ p a = 0
    rw [← hpRing]
    rfl
  have range_iff (B : Type u) [CommRing B] [Algebra k B]
      (θ : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B)) :
      θ ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k B) ↔
        ∃ z : AffineEtaleReduction.affine (A := k) B ⟶ N,
          z ≫ j = InitialTauCetiGammaPoints.pointsMulEquiv G B θ := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    rw [← hrange B θ]
    constructor
    · intro h a ha
      exact h a ((hmem a).mpr ha)
    · intro h a ha
      exact h a ((hmem a).mp ha)
  have evaluation (B : Type u) [CommRing B] [Algebra k B]
      (θ : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B))
      (a : NaiveOrthogonal.globalRing G) :
      RightInvariantAffinePointCriterion.evaluate G B
        (InitialTauCetiGammaPoints.pointsMulEquiv G B θ) a = θ.ofConv a := by
    exact congrArg (fun f : NaiveOrthogonal.globalRing G →+* B => f a)
      (InitialTauCetiGammaPoints.coefficients G B θ)
  refine ⟨I, hI, hn, ?_⟩
  intro a
  rw [oldCriterion a,
    TauCeti.HopfIdeal.mem_coinvariants_iff_forall_mul (H := H) (I := I) (h := a)]
  constructor
  · intro ha B g n hn
    obtain ⟨z, hz⟩ := (range_iff B n).mp hn
    have he := ha B (InitialTauCetiGammaPoints.pointsMulEquiv G B g) z
    rw [hz, ← map_mul, evaluation, evaluation] at he
    exact he
  · intro ha B _ _ g z
    let E := InitialTauCetiGammaPoints.pointsMulEquiv G B
    let θ := E.symm g
    let n := E.symm (z ≫ j)
    have hn : n ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k B) :=
      (range_iff B n).mpr ⟨z, (E.apply_symm_apply (z ≫ j)).symm⟩
    have he := ha (CommAlgCat.of k B) θ n hn
    rw [← evaluation B (θ * n) a, ← evaluation B θ a] at he
    simpa only [map_mul, E, θ, n, MulEquiv.apply_symm_apply] using he
/-- Identity coefficients give both inclusion triangles and the Scheme square. -/
def Comparison : Prop :=
  Coinvariants j ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalInvariants := RightInvariantAffine.invariants j
  letI : Algebra k originalInvariants := inferInstance
  let originalInclusion : originalInvariants →+* NaiveOrthogonal.globalRing G :=
    originalInvariants.val.toRingHom
  let originalProjection : G.left ⟶ Spec (CommRingCat.of originalInvariants) :=
    (RightInvariantAffine.projection j).left
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ I : TauCeti.HopfIdeal k (NaiveOrthogonal.globalRing G),
    I.toIdeal = originalIdeal ∧ I.IsNormal ∧
    ∃ e : originalInvariants ≃ₐ[k] I.coinvariants,
      I.coinvariants.val.toRingHom.comp e.toAlgHom.toRingHom = originalInclusion ∧
      originalInclusion.comp e.symm.toAlgHom.toRingHom = I.coinvariants.val.toRingHom ∧
      (G.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) = originalProjection ∧
      originalProjection ≫ Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) =
        G.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)

/-- Proved scalar equality upgrades the literal carrier identity without a certificate. -/
theorem comparison
    (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
      (GroupSchemeKernel.pointHom j X).range.Normal) : Comparison j := by
  have hCoinvariants := coinvariants j hN
  refine ⟨hCoinvariants, ?_⟩
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
  let originalInvariants := RightInvariantAffine.invariants j
  letI : Algebra k originalInvariants := inferInstance
  let originalInclusion : originalInvariants →+* NaiveOrthogonal.globalRing G :=
    originalInvariants.val.toRingHom
  let originalScalar : k →+* NaiveOrthogonal.globalRing G :=
    algebraMap k (NaiveOrthogonal.globalRing G)
  let originalProjection : G.left ⟶ Spec (CommRingCat.of originalInvariants) :=
    (RightInvariantAffine.projection j).left
  have hprojection : originalProjection = G.left.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom originalInclusion) := by
    exact congrArg (fun f => f.left) (RightInvariantAffine.projection_expression j)
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Bialgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨I, hI, hn, heq⟩ := hCoinvariants.2
  have hscalar : algebraMap k (NaiveOrthogonal.globalRing G) = originalScalar := by
    exact congrArg
      (fun S : Algebra k (NaiveOrthogonal.globalRing G) =>
        @algebraMap k (NaiveOrthogonal.globalRing G) _ _ S)
      (TauCetiGamma.algebra_eq G)
  let e : originalInvariants ≃ₐ[k] I.coinvariants :=
    { toFun := fun a => ⟨a.val, (heq a.val).mp a.property⟩
      invFun := fun a => ⟨a.val, (heq a.val).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun x => Subtype.ext (congrArg (fun f : k →+* NaiveOrthogonal.globalRing G => f x)
        hscalar).symm }
  have hleft : I.coinvariants.val.toRingHom.comp e.toAlgHom.toRingHom =
      originalInclusion := by
    ext a
    rfl
  have hright : originalInclusion.comp e.symm.toAlgHom.toRingHom =
      I.coinvariants.val.toRingHom := by
    ext a
    rfl
  refine ⟨I, hI, hn, e, hleft, hright, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_comp]
    change G.left.isoSpec.hom ≫ Spec.map
      (CommRingCat.ofHom (I.coinvariants.val.toRingHom.comp e.toAlgHom.toRingHom)) = _
    rw [hleft]
    exact hprojection.symm
  · change originalProjection ≫ Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) = _
    rw [hprojection, Category.assoc, ← Spec.map_comp]
    change G.left.isoSpec.hom ≫ Spec.map
      (CommRingCat.ofHom (originalInclusion.comp e.symm.toAlgHom.toRingHom)) = _
    rw [hright]

end LocalDensityMass.TauCetiCoinvariants
