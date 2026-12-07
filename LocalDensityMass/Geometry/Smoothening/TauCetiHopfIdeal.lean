import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullbackInitial
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel

/-! The ordinary whole ideal of the same closed subgroup is a imported Hopf ideal. This directly uses the frozen kernel/quotient API. It is
separate from TauCeti's codomain augmentation-extension kernelHopfIdeal.
The algebra quotient here represents the subgroup N, not the invariant quotient G/N. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.TauCetiHopfIdeal
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {N G : Over (NaiveOrthogonal.Base (A := k))}
variable [IsAffine N.left] [IsAffine G.left] [GrpObj N] [GrpObj G]
variable (j : N ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]

/-- Constructed whole-kernel output; no Hopf or quotient certificate is an input. -/
def WholeKernel : Prop :=
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  let originalIdeal := RingHom.ker originalPullback
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  ∃ (p : NaiveOrthogonal.globalRing G →ₐc[k] NaiveOrthogonal.globalRing N)
    (hp : Function.Surjective p),
    p.toAlgHom.toRingHom = originalPullback ∧
    let I := TauCeti.HopfIdeal.kerOfSurjective p hp
    I.toIdeal = originalIdeal ∧
    ∃ e : (NaiveOrthogonal.globalRing G ⧸ I.toIdeal) ≃ₐc[k] NaiveOrthogonal.globalRing N,
      e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) = p ∧
      e.symm.toBialgHom.comp p = Bialgebra.Quotient.mkBialgHom I.toIdeal

/-- Closedness supplies surjectivity internally. The imported whole
quotient equivalence retains both projection triangles. -/
theorem wholeKernel : WholeKernel j := by
  let originalPullback := (NaiveOrthogonal.globalPullback j).toRingHom
  have originalSurjective : Function.Surjective originalPullback :=
    AffineClosedSubgroupCoordinates.surjective j
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing N) := TauCetiGamma.hopfAlgebra N
  letI : HopfAlgebra k (NaiveOrthogonal.globalRing G) := TauCetiGamma.hopfAlgebra G
  letI : Algebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toAlgebra
  letI : Algebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toAlgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing N) :=
    (TauCetiGamma.hopfAlgebra N).toBialgebra.toCoalgebra
  letI : Coalgebra k (NaiveOrthogonal.globalRing G) :=
    (TauCetiGamma.hopfAlgebra G).toBialgebra.toCoalgebra
  obtain ⟨p, hp⟩ := TauCetiGammaPullback.exists_originalPullback j
  have hsurj : Function.Surjective p := by
    intro z
    obtain ⟨a, ha⟩ := originalSurjective z
    refine ⟨a, ?_⟩
    change p.toAlgHom.toRingHom a = z
    rw [hp]
    exact ha
  let I := TauCeti.HopfIdeal.kerOfSurjective p hsurj
  have hI : I.toIdeal = RingHom.ker originalPullback := by
    rw [TauCeti.HopfIdeal.kerOfSurjective_toIdeal]
    exact congrArg RingHom.ker hp
  let e := TauCeti.HopfIdeal.kerLiftBialgEquiv p hsurj
  have hforward : e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) = p := by
    ext a
    change TauCeti.HopfIdeal.kerLiftBialgEquiv p hsurj
      (Ideal.Quotient.mk I.toIdeal a) = p a
    rw [TauCeti.HopfIdeal.kerLiftBialgEquiv_apply,
      TauCeti.HopfIdeal.kerLiftBialgHom_mk]
  refine ⟨p, hsurj, hp, hI, e, hforward, ?_⟩
  ext a
  apply e.injective
  change e (e.symm (p a)) = e ((Bialgebra.Quotient.mkBialgHom I.toIdeal) a)
  rw [e.apply_symm_apply]
  exact (congrArg (fun z : NaiveOrthogonal.globalRing G →ₐc[k]
    NaiveOrthogonal.globalRing N => z a) hforward).symm

end LocalDensityMass.TauCetiHopfIdeal
