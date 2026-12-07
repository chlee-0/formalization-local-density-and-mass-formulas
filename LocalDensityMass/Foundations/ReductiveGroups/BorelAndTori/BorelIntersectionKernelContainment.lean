import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelIntersectionChartStability
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.AffineChartSubgroupOrbit
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.StableChartOrbitFixed
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExteriorFlagOrbitProper
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusDictionary

/-! The same affine cover proves constancy at each rational translate.
The universal point of the acting group then belongs to every Borel. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionKernelContainment

open AffineEtaleReduction AffineChartSubgroupOrbit StableChartOrbitFixed
  RetainedSubgroupOrbitAction ReducedBorelIntersection BorelIntersectionChartStability

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

universe u

section StableCover

variable {k H Q : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [_root_.IsReduced H]
  [CommRing Q] [HopfAlgebra k Q]
  {O : Over (NaiveOrthogonal.Base (A := k))}
  [IsProper O.hom] [ConnectedSpace (affine (A := k) H).left]

/-- The subgroup orbit map is constant at each rational point of the stable cover. -/
theorem leftOrbit_eq_constant_of_stableCover
    (a : affine (A := k) Q ⊗ O ⟶ O) (j : affine (A := k) H ⟶ affine (A := k) Q)
    [IsMonHom j] {L : Type*} (U : L → O.left.Opens) (hcover : iSup U = ⊤)
    (haff : ∀ n, IsAffineOpen (U n))
    (hs : ∀ n, a.left ⁻¹ᵁ U n = (snd (affine (A := k) Q) O).left ⁻¹ᵁ U n)
    (hunit : (η[affine (A := k) Q] ▷ O) ≫ a = (λ_ O).hom)
    (hmul : (μ[affine (A := k) Q] ▷ O) ≫ a =
      (α_ (affine (A := k) Q) (affine (A := k) Q) O).hom ≫ (affine (A := k) Q ◁ a) ≫ a)
    (hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g)
    (x : affine (A := k) k ⟶ O) :
    lift j (affineMap (Algebra.ofId k H) ≫ x) ≫ a =
      affineMap (Algebra.ofId k H) ≫ x := by
  have hx : x.left (IsLocalRing.closedPoint k) ∈ iSup U := by
    rw [hcover]
    trivial
  obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
  have hc := isClosed_range_leftOrbit a j U hcover haff hs hunit hmul hH x
  letI : IsReduced (affine (A := k) H).left := inferInstanceAs (IsReduced (Spec (.of H)))
  exact constant_leftOrbit_of_stableAffineChart a j x (U n) (haff n) hunit (hs n) hn hc

end StableCover

section BorelFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  (J : HopfIdeal k G) (j : affine (A := k) H ⟶ affine (A := k) (G ⧸ J.toIdeal))

/-- The value of the ambient inclusion on the universal point of the acting group. -/
def ambientUniversalPoint : WithConv (G →ₐ[k] H) :=
  WithConv.toConv (coordinates G (j ≫ BorelQuotientGeometry.inclusion G J))

variable {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]
  (m : M) (hm : Module.IsUnimodular k m)

local notation "O" => Over.mk (projectiveOrbitToSpec (H := G) m hm)

private def orbitProjection : affine (A := k) G ⟶ O :=
  Over.homMk (toProjectiveOrbit (H := G) m hm)
    (toProjectiveOrbit_projectiveOrbitToSpec (H := G) m hm)

/-- Constancy at the translate by g puts the universal point in the whole conjugate Borel. -/
theorem conjugate_ideal_le_ker_of_constant
    (B : HopfIdeal k G) (hline : (k ∙ m).stabilizerHopfIdeal G = B)
    (g : WithConv (G →ₐ[k] k))
    (hc :
      let x := affineMap g.ofConv ≫ orbitProjection G m hm
      lift j (affineMap (Algebra.ofId k H) ≫ x) ≫ subgroupOrbitAction G J m hm =
        affineMap (Algebra.ofId k H) ≫ x) :
    (B.conjugate g).toIdeal ≤ RingHom.ker (ambientUniversalPoint G J j).ofConv := by
  let p := ambientUniversalPoint G J j
  let gH : WithConv (G →ₐ[k] H) := AlgHom.mapValue (H := G) (Algebra.ofId k H) g
  let t : affine (A := k) H ⟶ affine (A := k) G :=
    affineMap (Algebra.ofId k H) ≫ affineMap g.ofConv
  let e := BorelTorusComparison.pointsEquiv (K := k) G H
  have hg : affineMap gH.ofConv = t := by
    change affineMap ((AlgHom.mapValue (H := G) (Algebra.ofId k H) g).ofConv) = _
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, affineMap_comp]
  have hread (q : WithConv (G →ₐ[k] H)) : affineMap q.ofConv = e q := by
    apply e.symm.injective
    rw [BorelTorusComparison.pointsEquiv_symm_affineMap, MulEquiv.symm_apply_apply,
      WithConv.toConv_ofConv]
  have hp : e p = j ≫ BorelQuotientGeometry.inclusion G J :=
    (hread p).symm.trans (affineMap_coordinates G _)
  have hprod : affineMap (p * gH).ofConv = (j ≫ BorelQuotientGeometry.inclusion G J) * t := by
    rw [hread, map_mul, hp, ← hread gH, hg]
  have hlifts := subgroupOrbitAction_on_lifts G J m hm j t
  change lift j (t ≫ orbitProjection G m hm) ≫ subgroupOrbitAction G J m hm =
    ((j ≫ BorelQuotientGeometry.inclusion G J) * t) ≫ orbitProjection G m hm at hlifts
  have hfixed : lift j (t ≫ orbitProjection G m hm) ≫ subgroupOrbitAction G J m hm =
      t ≫ orbitProjection G m hm := by
    simpa only [t, Category.assoc] using hc
  have hfibre : affineMap gH.ofConv ≫ orbitProjection G m hm =
      affineMap (p * gH).ofConv ≫ orbitProjection G m hm := by
    rw [hg, hprod, ← hlifts, hfixed]
  have hcoset := (BorelProjectiveModel.borel_orbit_fiber_iff G B m hm hline
    (CommAlgCat.of k H) gH (p * gH)).mp (congrArg (fun f => f.left) hfibre)
  have hmem : gH⁻¹ * p * gH ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k H) := by
    simpa only [mul_assoc] using QuotientGroup.eq.mp hcoset
  have hconj := (CommHopfAlgCat.pointConjugation_mem_conjugate_iff B g
    (CommAlgCat.of k H) (gH⁻¹ * p * gH)).mpr hmem
  have hcancel : gH * (gH⁻¹ * p * gH) * gH⁻¹ = p := by simp [mul_assoc]
  change gH * (gH⁻¹ * p * gH) * gH⁻¹ ∈
    CommHopfAlgCat.quotientPointsSubgroup G.obj (B.conjugate g) (CommAlgCat.of k H) at hconj
  rw [hcancel, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hconj
  intro y hy
  exact RingHom.mem_ker.mpr (hconj y (HopfIdeal.mem_toIdeal.mp hy))

end BorelFibre

section Intersection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [_root_.IsReduced H] [ConnectedSpace (affine (A := k) H).left]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [IrreducibleSpace (PrimeSpectrum G)] [Algebra.Smooth k G]
  {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "I" => intersectionHopfIdeal G T
local notation "S" => affine (A := k) (FiniteTypeCommHopfAlgCat.quotient G I)
local notation "N" => BialgHom.normalizerPoints π hπ

/-- A reduced connected unipotent acting group in the Borel intersection
lies in every Borel, tested on its universal point over its Hopf algebra. -/
theorem all_borel_ideals_le_ker
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (j : affine (A := k) H ⟶ S) [IsMonHom j]
    (hH : ∀ p : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint p)
    (C : HopfIdeal k G) (hC : HopfIdeal.IsBorelOverAlgClosed k G C) :
    C.toIdeal ≤ RingHom.ker (ambientUniversalPoint G I j).ofConv := by
  obtain ⟨M, hAdd, hModule, hComodule, hFinite, m, hm, hline⟩ :=
    BorelProjectiveModel.exists_line_stabilizer G B
  letI := hAdd
  letI := hModule
  letI := hComodule
  letI := hFinite
  let O := Over.mk (projectiveOrbitToSpec (H := G) m hm)
  let a : S ⊗ O ⟶ O := subgroupOrbitAction G I m hm
  letI : IsProper O.hom :=
    (ExteriorFlagOrbitProper.properAndClosedRangeOfBorelStabilizer G B hB m hm hline).1
  obtain ⟨b, hcover, hcharts⟩ :=
    exists_intersection_stable_affine_chart_cover G π hπ m hm hG hT B hB hBT hline
  let U (n : N) : O.left.Opens :=
    projectiveOrbitι (H := G) m hm ⁻¹ᵁ
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
        (SymmetricAlgebra.ι k (Module.Dual k M)
          (b.comp (basePointsRepresentation (R := k) (H := G) M n.val⁻¹)))
  obtain ⟨g, hg⟩ := isBorelOverAlgClosed_exists_conjugate_eq hB hC
  rw [← hg]
  apply conjugate_ideal_le_ker_of_constant G I j m hm B hline g
  exact leftOrbit_eq_constant_of_stableCover a j U hcover
    (fun n => (hcharts n).1) (fun n => (hcharts n).2.2)
    (subgroupOrbitAction_unitor G I m hm) (subgroupOrbitAction_associator G I m hm) hH _

/-- The closed acting inclusion determines one quotient Hopf algebra, and the
ideal of every Borel lies below its whole defining Hopf ideal. -/
theorem exists_quotient_with_all_borel_ideals_le
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (j : affine (A := k) H ⟶ S) [IsMonHom j] [IsClosedImmersion j.left]
    (hH : ∀ p : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint p) :
    ∃ (θ : G →ₐc[k] H) (hθ : Function.Surjective θ),
      affineMap (θ : G →ₐ[k] H) = j ≫ BorelQuotientGeometry.inclusion G I ∧
      ∀ C : HopfIdeal k G, HopfIdeal.IsBorelOverAlgClosed k G C →
        C ≤ HopfIdeal.kerOfSurjective θ hθ := by
  let i := BorelQuotientGeometry.inclusion G I
  letI : IsMonHom i := BorelQuotientGeometry.inclusion_isMonHom G I
  letI : IsClosedImmersion i.left := BorelQuotientGeometry.inclusion_closed G I
  let τ := j ≫ i
  letI : IsMonHom τ := by
    change IsMonHom (j ≫ i)
    infer_instance
  letI : IsClosedImmersion τ.left := by
    change IsClosedImmersion (j.left ≫ i.left)
    infer_instance
  obtain ⟨θ, hθ, hτ⟩ := BorelTorusDictionary.exists_bialgHom_of_closed G H
    (LocalDensityMass.Foundations.ReductiveGroups.comultiplication_specGroup H)
    (LocalDensityMass.Foundations.ReductiveGroups.counit_specGroup H) τ
  have hcoords : (θ : G →ₐ[k] H) = (ambientUniversalPoint G I j).ofConv := by
    change (θ : G →ₐ[k] H) = coordinates G τ
    rw [← hτ, coordinates_affineMap]
  refine ⟨θ, hθ, hτ, ?_⟩
  intro C hC y hy
  apply (HopfIdeal.mem_kerOfSurjective θ hθ).mpr
  change (θ : G →ₐ[k] H) y = 0
  rw [hcoords]
  exact RingHom.mem_ker.mp
    (all_borel_ideals_le_ker G π hπ hG hT B hB hBT j hH C hC (HopfIdeal.mem_toIdeal.mpr hy))

end Intersection

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionKernelContainment
