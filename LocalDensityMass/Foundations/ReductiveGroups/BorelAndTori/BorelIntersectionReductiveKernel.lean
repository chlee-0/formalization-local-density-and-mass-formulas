import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelIntersectionKernelNormality
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelIntersectionKernelContainment
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SolvableDiagonalKernel
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.AffineGroupUnipotentPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-! The chosen split diagonal kernel is trivial in the reductive ambient
group. The Laurent comparison therefore identifies the reduced
Borel intersection with a split diagonal group. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  TauCeti WithConv
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionReductiveKernel

open AffineEtaleReduction ReducedBorelIntersection SolvableDiagonalKernel
  BorelIntersectionKernelNormality BorelIntersectionKernelContainment

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

universe u

section HopfQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)

set_option maxHeartbeats 1000000 in
/-- Composing the quotient inclusion with the ambient inclusion gives the subgroup map. -/
theorem quotientInclusion_ambient {I P : HopfIdeal k G} (hIP : I ≤ P) :
    quotientInclusion G hIP ≫ BorelQuotientGeometry.inclusion G I =
      BorelQuotientGeometry.inclusion G P := by
  change affineMap (_root_.CommHopfAlgCat.quotientMapOfLe G.obj hIP).hom.toAlgHom ≫
    affineMap (_root_.CommHopfAlgCat.mkQuotient G.obj I).hom.toAlgHom =
      affineMap (_root_.CommHopfAlgCat.mkQuotient G.obj P).hom.toAlgHom
  rw [← affineMap_comp]
  exact congrArg
    (fun f : G.obj ⟶ _root_.CommHopfAlgCat.quotient G.obj P => affineMap f.hom.toAlgHom)
    (_root_.CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe G.obj hIP)

variable (θ : G →ₐc[k] H) (hθ : Function.Surjective θ)

/-- An augmentation kernel makes the universal map the unit point. -/
theorem affineMap_eq_one_of_augmentation
    (D : HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.augmentation k G) :
    affineMap (θ : G →ₐ[k] H) = 1 := by
  apply (coordinatesEquiv G).injective
  change coordinates G (affineMap (θ : G →ₐ[k] H)) =
    coordinates G (1 : affine (A := k) H ⟶ affine (A := k) G)
  rw [coordinates_affineMap, coordinates_one, LocalDensityMass.Foundations.ReductiveGroups.counit_specGroup G]
  apply AlgHom.ext
  intro x
  let ε := Bialgebra.counitAlgHom k G
  have hzero : ε (x - algebraMap k G (ε x)) = 0 := by
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have hmem : x - algebraMap k G (ε x) ∈ HopfIdeal.kerOfSurjective θ hθ := by
    rw [D]
    exact (HopfIdeal.mem_augmentation k G).mpr hzero
  have hz := (HopfIdeal.mem_kerOfSurjective θ hθ).mp hmem
  change (θ : G →ₐ[k] H) (x - algebraMap k G (ε x)) = 0 at hz
  change (θ : G →ₐ[k] H) x = algebraMap k H (ε x)
  simpa only [map_sub, AlgHom.commutes, sub_eq_zero] using hz

variable [IsAlgClosed k] [Algebra.FiniteType k H] [_root_.IsReduced H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- The coordinate quotient is a unipotent-radical candidate.
Reductivity makes its defining ideal the augmentation ideal. -/
theorem kernel_eq_augmentation_of_reductive (hG : reductiveCommHopfAlgProperty k G)
    (hn : (HopfIdeal.kerOfSurjective θ hθ).IsNormal)
    (hu : ∀ p : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint p) :
    HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.augmentation k G := by
  let D := HopfIdeal.kerOfSurjective θ hθ
  let Hf : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨_root_.CommHopfAlgCat.of k H, (finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩
  let e := _root_.CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (_root_.CommHopfAlgCat.ofHom θ) hθ
  let ef : FiniteTypeCommHopfAlgCat.quotient G D ≅ Hf := ObjectProperty.isoMk _ e
  have hc : geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G D).obj :=
    (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm
      ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr inferInstance)
  have hs : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k (_root_.CommHopfAlgCat.of k H))
  have huH : smoothUnipotentCommHopfAlgProperty k Hf :=
    (smoothUnipotentCommHopfAlgProperty.iff_smooth_and_forall_isUnipotentPoint (A := Hf) k).mpr
      ⟨hs, hu⟩
  have huD : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G D) :=
    (smoothUnipotentCommHopfAlgProperty k).prop_of_iso ef.symm huH
  exact (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff G).mp
    hG.unipotentRadicalDefiningIdeal_eq_augmentation D ⟨hn, hc, huD⟩

end HopfQuotient

section SplitProjection

variable {k : Type u} [Field k]
  {D E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D] [GrpObj E]

/-- A split projection with unit kernel inclusion has the given section as its inverse. -/
theorem split_comp_eq_id_of_kernel_unit
    (q : D ⟶ E) [IsMonHom q] (s : E ⟶ D) [IsMonHom s] (hs : s ≫ q = 𝟙 E)
    (hK : GroupSchemeKernel.inclusion q = 1) : q ≫ s = 𝟙 D := by
  let d : D ⟶ D := (𝟙 D) * (q ≫ s)⁻¹
  have hd : d ≫ q = 1 := by
    dsimp only [d]
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp, Category.assoc,
      hs, Category.comp_id, mul_inv_cancel]
  have hu : d = 1 := by
    rw [← GroupSchemeKernel.lift_inclusion q d hd, hK, MonObj.comp_one]
  exact (mul_inv_eq_one.mp hu).symm

end SplitProjection

section SelectedKernel

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G]
  [Algebra.Smooth k G] [IrreducibleSpace (PrimeSpectrum G)]
  {X : Type u} [CommGroup X] (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)

local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "I" => intersectionHopfIdeal G T
local notation "P" => reducedIdentityHopfIdeal G T
local notation "Q" => affine (A := k) (FiniteTypeCommHopfAlgCat.quotient G P)
local notation "S" => affine (A := k) (FiniteTypeCommHopfAlgCat.quotient G I)

local instance triangularGroup (n : ℕ) : GrpObj (Unitriangular.object k n) :=
  Unitriangular.groupObject k n

variable {E : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E]
  {R : Type u} [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]

local instance kernelGroup {D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D]
    (q : D ⟶ E) [IsMonHom q] :
    GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q

/-- The selected kernel has an ambient quotient with the inclusion
and with augmentation as its defining ideal. -/
theorem exists_diagonalKernel_augmentation
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hRed : reductiveCommHopfAlgProperty k G)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (q : Q ⟶ E) [IsMonHom q] (s : E ⟶ Q) [IsMonHom s] (hs : s ≫ q = 𝟙 E)
    (e : E ≅ affine (A := k) R) [IsMonHom e.hom]
    {L : Type u} (c : Module.Basis L k R)
    (hΔ : ∀ l, comultiplication (A := k) R (c l) = c l ⊗ₜ[k] c l)
    (hε : ∀ l, counit (A := k) R (c l) = 1)
    (n : ℕ) (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k n)
    [IsMonHom f] [IsClosedImmersion f.left] :
    let K := GroupSchemeKernel.object q
    let H := NaiveOrthogonal.globalRing K
    letI : IsAffine (Q).left := BorelQuotientGeometry.isAffine G P
    letI : LocallyOfFiniteType (Q).hom := BorelQuotientGeometry.locallyOfFiniteType G P
    letI : IsAffine K.left := (GroupSchemeKernel.geometry q).1
    letI : GrpObj K := GroupSchemeKernel.groupObject q
    let hHopf := TauCetiGamma.hopfAlgebra K
    letI : HopfAlgebra k H := hHopf
    letI : Bialgebra k H := hHopf.toBialgebra
    letI : Algebra k H := hHopf.toBialgebra.toAlgebra
    letI : Coalgebra k H := hHopf.toBialgebra.toCoalgebra
    ∃ (θ : G →ₐc[k] H) (hθ : Function.Surjective θ),
      affineMap (θ : G →ₐ[k] H) =
        (AffineGroupUnipotentPoints.specIso K).hom ≫
          GroupSchemeKernel.inclusion q ≫ BorelQuotientGeometry.inclusion G P ∧
      HopfIdeal.kerOfSurjective θ hθ = HopfIdeal.augmentation k G := by
  let K := GroupSchemeKernel.object q
  let i := GroupSchemeKernel.inclusion q
  letI : GrpObj K := GroupSchemeKernel.groupObject q
  letI : IsMonHom i := GroupSchemeKernel.inclusion_isMonHom q
  letI : IsClosedImmersion i.left := GroupSchemeKernel.inclusion_closed q
  letI : IsAffine (Q).left := BorelQuotientGeometry.isAffine G P
  letI : LocallyOfFiniteType (Q).hom := BorelQuotientGeometry.locallyOfFiniteType G P
  obtain ⟨ha, hft⟩ := GroupSchemeKernel.geometry q
  letI : IsAffine K.left := ha
  letI : LocallyOfFiniteType K.hom := hft
  obtain ⟨r, hr⟩ := exists_kernelRetraction q s hs
  letI : ConnectedSpace (Q).left :=
    geometricallyConnectedCommHopfAlgProperty.connectedSpace (k := k)
      (reducedIdentity_geometricallyConnected G T)
  letI : ConnectedSpace K.left := connectedSpace_of_retraction i r hr
  letI : _root_.IsReduced (FiniteTypeCommHopfAlgCat.quotient G P) :=
    reducedIdentity_isReduced G T
  let eqQ := NaiveOrthogonal.affineGlobalEquiv (A := k) (FiniteTypeCommHopfAlgCat.quotient G P)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing Q) :=
    isReduced_of_injective eqQ.toRingEquiv eqQ.injective
  let H := NaiveOrthogonal.globalRing K
  letI : _root_.IsReduced H := isReduced_of_retraction i r hr
  let hHopf := TauCetiGamma.hopfAlgebra K
  letI : HopfAlgebra k H := hHopf
  letI : Bialgebra k H := hHopf.toBialgebra
  letI : Algebra k H := hHopf.toBialgebra.toAlgebra
  letI : Coalgebra k H := hHopf.toBialgebra.toCoalgebra
  letI : Algebra.FiniteType k H := AffineGroupUnipotentPoints.coordinateFinite K
  let hConn := AffineGroupUnipotentPoints.spec_connected K
  letI : ConnectedSpace (affine (A := k) H).left := hConn
  letI : ConnectedSpace (PrimeSpectrum H) := hConn
  let u := AffineGroupUnipotentPoints.specIso K
  let hIP := intersectionHopfIdeal_le_reducedIdentity G T
  let p := quotientInclusion G hIP
  letI : IsMonHom p := quotientInclusion_isMonHom G hIP
  letI : IsClosedImmersion p.left := quotientInclusion_closed G hIP
  let l : K ⟶ S := i ≫ p
  letI : IsMonHom l := by
    change IsMonHom (i ≫ p)
    infer_instance
  letI : IsClosedImmersion l.left := by
    change IsClosedImmersion (i.left ≫ p.left)
    infer_instance
  let j := u.hom ≫ l
  letI : IsMonHom j := AffineGroupUnipotentPoints.spec_comp_isMonHom K l
  letI : IsClosedImmersion j.left := AffineGroupUnipotentPoints.spec_comp_closed K l
  have hH : ∀ g : WithConv (H →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g :=
    AffineGroupUnipotentPoints.isUnipotentPoint K n
      (Unitriangular.embedding_twoPower K n f (affine (A := k) k))
  obtain ⟨θ, hθ, hθj, hBs⟩ :=
    exists_quotient_with_all_borel_ideals_le G π hπ hG hT B hB hBT j hH
  let iP := BorelQuotientGeometry.inclusion G P
  have hmap : affineMap (θ : G →ₐ[k] H) = u.hom ≫ i ≫ iP := by
    rw [hθj]
    dsimp only [j, l, p, iP]
    rw [Category.assoc, Category.assoc, quotientInclusion_ambient]
  letI : IsMonHom iP := BorelQuotientGeometry.inclusion_isMonHom G P
  let iG := i ≫ iP
  letI : IsMonHom iG := by
    change IsMonHom (i ≫ iP)
    infer_instance
  have hp : (affineMap (θ : G →ₐ[k] H)) ^ (2 ^ n) = 1 := by
    rw [hmap]
    let a := GroupSchemeKernel.pointHom iG (affine (A := k) H)
    change (a u.hom) ^ (2 ^ n) = 1
    rw [← map_pow, Unitriangular.embedding_twoPower K n f _ u.hom, map_one]
  have hn := kernel_isNormal_of_diagonal_iso G T q e c hΔ hε u θ hθ hmap hBs n hp
  exact ⟨θ, hθ, hmap, kernel_eq_augmentation_of_reductive G θ hθ hRed hn hH⟩

/-- The inclusion of the selected diagonal kernel equals the unit on its whole scheme. -/
theorem diagonalKernel_inclusion_eq_one
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hRed : reductiveCommHopfAlgProperty k G)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T)
    (B : HopfIdeal k G) (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hBT : B ≤ T)
    (q : Q ⟶ E) [IsMonHom q] (s : E ⟶ Q) [IsMonHom s] (hs : s ≫ q = 𝟙 E)
    (e : E ≅ affine (A := k) R) [IsMonHom e.hom]
    {L : Type u} (c : Module.Basis L k R)
    (hΔ : ∀ l, comultiplication (A := k) R (c l) = c l ⊗ₜ[k] c l)
    (hε : ∀ l, counit (A := k) R (c l) = 1)
    (n : ℕ) (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k n)
    [IsMonHom f] [IsClosedImmersion f.left] :
    GroupSchemeKernel.inclusion q = 1 := by
  let K := GroupSchemeKernel.object q
  let i := GroupSchemeKernel.inclusion q
  letI : IsAffine (Q).left := BorelQuotientGeometry.isAffine G P
  letI : LocallyOfFiniteType (Q).hom := BorelQuotientGeometry.locallyOfFiniteType G P
  letI : IsAffine K.left := (GroupSchemeKernel.geometry q).1
  letI : GrpObj K := GroupSchemeKernel.groupObject q
  let H := NaiveOrthogonal.globalRing K
  let hHopf := TauCetiGamma.hopfAlgebra K
  letI : HopfAlgebra k H := hHopf
  letI : Bialgebra k H := hHopf.toBialgebra
  letI : Algebra k H := hHopf.toBialgebra.toAlgebra
  letI : Coalgebra k H := hHopf.toBialgebra.toCoalgebra
  obtain ⟨θ, hθ, hmap, hAug⟩ := exists_diagonalKernel_augmentation
    G π hπ hG hRed hT B hB hBT q s hs e c hΔ hε n f
  let u := AffineGroupUnipotentPoints.specIso K
  let iP := BorelQuotientGeometry.inclusion G P
  letI : IsMonHom iP := BorelQuotientGeometry.inclusion_isMonHom G P
  have hmap' : affineMap θ.toAlgHom = u.hom ≫ i ≫ iP := hmap
  have hunit := affineMap_eq_one_of_augmentation G θ hθ hAug
  letI : Mono iP := BorelQuotientGeometry.inclusion_mono G P
  apply (cancel_mono iP).mp
  apply (cancel_epi u.hom).mp
  rw [MonObj.one_comp, MonObj.comp_one, ← hmap']
  exact hunit

local notation "Lattice" m:max => Multiplicative (Fin m → ℤ)
local notation "Laurent" m:max => MonoidAlgebra k (Lattice m)

/-- The same Laurent group and its group-like basis identify the reduced intersection after the selected diagonal kernel becomes trivial. -/
theorem exists_laurentIso_of_reductive
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hRed : reductiveCommHopfAlgProperty k G)
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    ∃ (m : ℕ) (lGroup : GrpObj (affine (A := k) (Laurent m))),
      letI := lGroup
      ∃ e : Q ≅ affine (A := k) (Laurent m),
        IsMonHom e.hom ∧
        (∀ l, comultiplication (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) =
          MonoidAlgebra.basis (Lattice m) k l ⊗ₜ[k] MonoidAlgebra.basis (Lattice m) k l) ∧
        (∀ l, counit (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) = 1) := by
  obtain ⟨B, hBT, hB⟩ := HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le (H := G) hT
  have hP := reducedIdentity_isBorelCandidate G T ⟨B, hB, hBT⟩
  obtain ⟨n, m, E, eg, lg, q, hq, e, s, f, he, hsm, hs, hfm, hfc, hΔ, hε⟩ :=
    exists_diagonalKernel_laurent_group G P hP
  letI := eg
  letI := lg
  letI := hq
  letI := he
  letI := hsm
  letI := hfm
  letI := hfc
  let c := (MonoidAlgebra.basis (Lattice m) k).reindex
    (Equiv.ulift.symm : Lattice m ≃ ULift.{u} (Lattice m))
  have hΔc (l : ULift.{u} (Lattice m)) : comultiplication (A := k) (Laurent m) (c l) =
      c l ⊗ₜ[k] c l := by
    simpa only [c, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ulift_apply] using hΔ l.down
  have hεc (l : ULift.{u} (Lattice m)) : counit (A := k) (Laurent m) (c l) = 1 := by
    simpa only [c, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ulift_apply] using hε l.down
  have hK := diagonalKernel_inclusion_eq_one G π hπ hG hRed hT B hB hBT
    q s hs e c hΔc hεc n f
  let d : Q ≅ E := ⟨q, s, split_comp_eq_id_of_kernel_unit q s hs hK, hs⟩
  refine ⟨m, lg, d ≪≫ e, ?_, hΔ, hε⟩
  change IsMonHom (q ≫ e.hom)
  infer_instance

end SelectedKernel

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionReductiveKernel
