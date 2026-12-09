import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPointNaturality
import LocalDensityMass.Geometry.Smoothening.TauCetiHopfIdeal
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic

/-! Whole subgroup ranges and normality of their Hopf ideals.
Only ordinary coordinate surjectivity is used to lift a map through Gamma(N). -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiHopfNormal
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
variable [IsAffine N.left] [IsAffine G.left] [GrpObj N] [GrpObj G]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]

/-- The entire defining ideal cuts out the subgroup on each value algebra. -/
def WholeRange : Prop :=
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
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
  ∃ (p : NaiveOrthogonal.globalRing G →ₐc[k] NaiveOrthogonal.globalRing N)
    (_ : Function.Surjective p),
    p.toAlgHom.toRingHom = originalPullback ∧
    ∀ (B : Type u) [CommRing B] [Algebra k B]
      (θ : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B)),
      (∀ a, p a = 0 → θ.ofConv a = 0) ↔
      ∃ z : AffineEtaleReduction.affine (A := k) B ⟶ N,
        z ≫ j = InitialTauCetiGammaPoints.pointsMulEquiv G B θ

/-- Lift an algebra map through the surjective Gamma(j), keeping nilpotents. -/
theorem wholeRange : WholeRange j := by
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  have originalSurjective : Function.Surjective originalPullback :=
    AffineClosedSubgroupCoordinates.surjective j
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
  obtain ⟨p, hp, hnat⟩ := TauCetiGammaPointNaturality.natural j
  have hsurj : Function.Surjective p := by
    intro z
    obtain ⟨a, ha⟩ := originalSurjective z
    refine ⟨a, ?_⟩
    change p.toAlgHom.toRingHom a = z
    rw [hp]
    exact ha
  refine ⟨p, hsurj, hp, ?_⟩
  intro B _ _ θ
  constructor
  · intro hθ
    have hker : RingHom.ker p.toAlgHom.toRingHom ≤ RingHom.ker θ.ofConv.toRingHom := by
      intro a ha
      exact hθ a ha
    let ψ := AlgHom.liftOfSurjective p.toAlgHom hsurj θ.ofConv hker
    have hψ : ψ.comp p.toAlgHom = θ.ofConv :=
      AlgHom.liftOfSurjective_comp p.toAlgHom hsurj θ.ofConv hker
    refine ⟨InitialTauCetiGammaPoints.pointsMulEquiv N B (WithConv.toConv ψ), ?_⟩
    have hn := hnat B (WithConv.toConv ψ)
    rw [hψ] at hn
    exact hn.symm
  · rintro ⟨z, hz⟩ a ha
    let ψ := (InitialTauCetiGammaPoints.pointsMulEquiv N B).symm z
    have hn := hnat B ψ
    rw [(InitialTauCetiGammaPoints.pointsMulEquiv N B).apply_symm_apply, hz] at hn
    have heq := (InitialTauCetiGammaPoints.pointsMulEquiv G B).injective hn
    have hv := congrArg (fun t : WithConv (NaiveOrthogonal.globalRing G →ₐ[k] B) =>
      t.ofConv a) heq
    change ψ.ofConv (p a) = θ.ofConv a at hv
    rw [ha, map_zero] at hv
    exact hv.symm

/-- The old whole quotient packet is retained; its same ordinary ideal is normal. -/
def WholeNormal : Prop :=
  TauCetiHopfIdeal.WholeKernel j ∧
  let originalIdeal := RingHom.ker (NaiveOrthogonal.globalPullback j).toRingHom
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
    I.toIdeal = originalIdeal ∧ I.IsNormal

/-- All-Scheme normal range supplies imported whole Hopf-ideal normality. -/
theorem wholeNormal
    (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)),
      (GroupSchemeKernel.pointHom j X).range.Normal) : WholeNormal j := by
  refine ⟨TauCetiHopfIdeal.wholeKernel j, ?_⟩
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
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
  obtain ⟨p, hsurj, hp, hrange⟩ := wholeRange j
  let I := TauCeti.HopfIdeal.kerOfSurjective p hsurj
  have hI : I.toIdeal = RingHom.ker originalPullback := by
    rw [TauCeti.HopfIdeal.kerOfSurjective_toIdeal]
    exact congrArg RingHom.ker hp
  refine ⟨I, hI, ?_⟩
  let H := CommHopfAlgCat.of k (NaiveOrthogonal.globalRing G)
  apply (TauCeti.CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal H I).mpr
  intro B
  let E := InitialTauCetiGammaPoints.pointsMulEquiv G B
  let K := (GroupSchemeKernel.pointHom j (AffineEtaleReduction.affine (A := k) B)).range
  have heq : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I B =
      K.comap E.toMonoidHom := by
    ext θ
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    change (∀ a, a ∈ I → θ.ofConv a = 0) ↔
      E θ ∈ (GroupSchemeKernel.pointHom j (AffineEtaleReduction.affine (A := k) B)).range
    have hmem (a : NaiveOrthogonal.globalRing G) : a ∈ I ↔ p a = 0 := by
      rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.kerOfSurjective_toIdeal]
      rfl
    simp only [hmem]
    exact hrange B θ
  rw [heq]
  exact (hN (AffineEtaleReduction.affine (A := k) B)).comap E.toMonoidHom

end LocalDensityMass.TauCetiHopfNormal
