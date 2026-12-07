import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelIntersectionReductiveKernel
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusDictionary
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveCentreBorelIntersection
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.GeometricCentreBasis
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelPairTensor

/-! Identify the reduced identity component of the Borel intersection
with the given maximal torus in characteristic two. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TauCeti
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReductiveBorelIntersectionTorus

open AffineEtaleReduction ReducedBorelIntersection

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

universe u

section LaurentInclusion

variable {k : Type u} [Field k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) (P : HopfIdeal k G)

local notation "Q" => FiniteTypeCommHopfAlgCat.quotient G P

/-- Reading the inverse affine isomorphism after the inclusion
recovers the entire defining ideal of the quotient. -/
theorem kernel_eq_of_quotient_inclusion
    {R : Type u} [CommRing R] [_root_.HopfAlgebra k R]
    (e : affine (A := k) Q ≅ affine (A := k) R)
    (θ : G →ₐc[k] R) (hθ : Function.Surjective θ)
    (hmap : affineMap θ.toAlgHom = e.inv ≫ BorelQuotientGeometry.inclusion G P) :
    HopfIdeal.kerOfSurjective θ hθ = P := by
  let a := AffineKernelPairTensor.coordinatesEquiv e
  let q := BorelQuotientGeometry.quotientMap G P
  have hcoord : θ.toAlgHom = a.toAlgHom.comp q := by
    change θ.toAlgHom = (coordinates Q e.inv).comp (BorelQuotientGeometry.quotientMap G P)
    rw [BorelQuotientGeometry.inclusion, ← affineMap_coordinates Q e.inv, ← affineMap_comp] at hmap
    simpa only [coordinates_affineMap] using congrArg (coordinates G) hmap
  ext x
  rw [HopfIdeal.mem_kerOfSurjective]
  change θ.toAlgHom x = 0 ↔ x ∈ P
  rw [hcoord]
  change a (q x) = 0 ↔ x ∈ P
  have hzero : a (q x) = 0 ↔ q x = 0 := by
    simpa only [map_zero] using a.injective.eq_iff (a := q x) (b := 0)
  exact hzero.trans (FiniteTypeCommHopfAlgCat.mkQuotient_eq_zero_iff G P x)

local notation "Lattice" m:max => Multiplicative (Fin m → ℤ)
local notation "Laurent" m:max => MonoidAlgebra k (Lattice m)

/-- The quotient is a torus, using the given Laurent group and
its group-like basis on the whole coordinate algebra. -/
theorem torus_of_laurentIso (m : ℕ) [GrpObj (affine (A := k) (Laurent m))]
    (e : affine (A := k) Q ≅ affine (A := k) (Laurent m)) [IsMonHom e.hom]
    (hΔ : ∀ l, comultiplication (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) =
      MonoidAlgebra.basis (Lattice m) k l ⊗ₜ[k] MonoidAlgebra.basis (Lattice m) k l)
    (hε : ∀ l, counit (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) = 1) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P) := by
  have hcomul : comultiplication (A := k) (Laurent m) = Bialgebra.comulAlgHom k (Laurent m) := by
    apply AlgHom.toLinearMap_injective
    apply (MonoidAlgebra.basis (Lattice m) k).ext
    intro l
    refine (hΔ l).trans ?_
    symm
    change CoalgebraStruct.comul (R := k) (MonoidAlgebra.single l (1 : k)) =
      MonoidAlgebra.single l (1 : k) ⊗ₜ[k] MonoidAlgebra.single l (1 : k)
    rw [MonoidAlgebra.comul_single]
    simp
  have hcounit : counit (A := k) (Laurent m) = Bialgebra.counitAlgHom k (Laurent m) := by
    apply AlgHom.toLinearMap_injective
    apply (MonoidAlgebra.basis (Lattice m) k).ext
    intro l
    refine (hε l).trans ?_
    symm
    change CoalgebraStruct.counit (R := k) (MonoidAlgebra.single l (1 : k)) = 1
    rw [MonoidAlgebra.counit_single]
    simp
  let j := BorelQuotientGeometry.inclusion G P
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  letI : IsMonHom j := BorelQuotientGeometry.inclusion_isMonHom G P
  letI : IsClosedImmersion j.left := BorelQuotientGeometry.inclusion_closed G P
  let τ := e.inv ≫ j
  letI : IsMonHom τ := CategoryTheory.instIsMonHomComp _ _
  letI : IsClosedImmersion τ.left := by
    change IsClosedImmersion (e.inv.left ≫ j.left)
    infer_instance
  obtain ⟨θ, hθ, hmap⟩ := BorelTorusDictionary.exists_bialgHom_of_closed G (Laurent m) hcomul hcounit τ
  rw [← kernel_eq_of_quotient_inclusion G P e θ hθ hmap]
  exact BorelTorusDictionary.torus_of_laurent_surjective G m θ hθ

end LaurentInclusion

section Maximality

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "T" => HopfIdeal.kerOfSurjective π hπ

/-- The reduced identity component of the whole Borel intersection has
the given maximal torus's defining Hopf ideal. -/
theorem reducedIdentity_eq_torus
    (hRed : reductiveCommHopfAlgProperty k G) (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    reducedIdentityHopfIdeal G T = T := by
  have hG := (reductiveCommHopfAlgProperty_iff k G).mp hRed
  letI : Algebra.Smooth k G := hG.1
  letI : _root_.IsReduced G := TauCeti.isReduced_of_smooth k G
  letI : IrreducibleSpace (PrimeSpectrum G) :=
    geometricallyConnectedCommHopfAlgProperty.irreducibleSpace k G.obj hG.2.1
  let P := reducedIdentityHopfIdeal G T
  have hmax := (HopfIdeal.isMaximalTorus_iff k G.obj T).mp hT
  have hPT : P ≤ T := reducedIdentity_le_torus G T hmax.1
  obtain ⟨m, lGroup, e, he, hΔ, hε⟩ :=
    BorelIntersectionReductiveKernel.exists_laurentIso_of_reductive G π hπ hG.2.1 hRed hT
  letI := lGroup
  letI := he
  have hP : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P) :=
    torus_of_laurentIso G P m e hΔ hε
  exact le_antisymm hPT (hmax.2 P hP hPT)

end Maximality

/-- The Milne 17.61(a) input for the multiplicative-type criterion for the center in characteristic two. -/
theorem maximalTorusSelfCentralizing_charTwo
    (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
    (G : FiniteTypeCommHopfAlgCat.{u, u} K) (hRed : reductiveCommHopfAlgProperty K G) :
    MaximalTorusSelfCentralizing K G := by
  intro X _ π hπ hT
  have hG := (reductiveCommHopfAlgProperty_iff K G).mp hRed
  letI : Algebra.Smooth K G := hG.1
  let T := HopfIdeal.kerOfSurjective π hπ
  let I := intersectionHopfIdeal G T
  have hIdentity : T.toIdeal ≤ I.identityComponent.toIdeal.radical := by
    rw [← reducedIdentityHopfIdeal_toIdeal G T]
    exact HopfIdeal.toIdeal_le_toIdeal.mpr (reducedIdentity_eq_torus G π hπ hRed hT).ge
  exact ker_le_centralizer_of_borelIntersection_charTwo G hG.2.1 π hπ hT I
    (intersectionHopfIdeal_toIdeal G T) hIdentity

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReductiveBorelIntersectionTorus
