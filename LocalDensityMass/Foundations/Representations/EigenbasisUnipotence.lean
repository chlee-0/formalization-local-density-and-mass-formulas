import LocalDensityMass.Geometry.Kernel.Unipotence.QuotientKernelUnipotence

/-! Explicit eigenbases cancel nilpotent differences from one. This is the
linear endpoint of central semisimplicity, not a reductive-centre theorem.
No semisimplicity import, finite-dimensionality or nonzero-space premise. -/
noncomputable section
namespace LocalDensityMass.EigenbasisUnipotence
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- An eigenvector equation determines every endomorphism power,
including the zero vector and exponent zero. -/
theorem pow_apply (f : Module.End k V) (v : V) (a : k)
    (hv : f v = a • v) (r : ℕ) : (f^r) v = a^r • v := by
  induction r with
  | zero => simp
  | succ r hr => simp [pow_succ', Module.End.mul_apply, hr, hv, smul_smul, mul_comm]

/-- A nonzero eigenvector of an operator with nilpotent difference from one
has eigenvalue one. No choice of a semisimplicity definition is needed. -/
theorem eigenvalue_eq_one (f : Module.End k V) (v : V) (a : k)
    (hv : v ≠ 0) (ha : f v = a • v) (hf : IsNilpotent (f-1)) : a = 1 := by
  obtain ⟨r,hr⟩ := hf
  have he : (f-1) v = (a-1) • v := by simp [ha, sub_smul]
  have hp := pow_apply (f-1) v (a-1) he r
  rw [hr] at hp
  have hz : (a-1)^r = 0 := (smul_eq_zero.mp hp.symm).resolve_right hv
  exact sub_eq_zero.mp ((IsNilpotent.eq_zero : IsNilpotent (a-1) → a-1 = 0) ⟨r,hz⟩)

/-- An operator with an explicit eigenbasis and nilpotent difference from
one is the identity. Empty bases/zero spaces and infinite bases are included. -/
theorem eq_one (b : Module.Basis ι k V) (f : Module.End k V) (a : ι → k)
    (ha : ∀ i, f (b i) = a i • b i) (hf : IsNilpotent (f-1)) : f = 1 := by
  apply b.ext
  intro i
  have hi := eigenvalue_eq_one f (b i) (a i) (b.ne_zero i) (ha i) hf
  simp [ha i,hi]

/-- An injective representation detects the identity from an eigenbasis and represented nilpotence; faithfulness is an explicit hypothesis. -/
theorem point_eq_one {G : Type*} [Group G] (ρ : G →* Module.End k V)
    (hρ : Function.Injective ρ) (g : G) (b : Module.Basis ι k V) (a : ι → k)
    (ha : ∀ i, ρ g (b i) = a i • b i) (hg : IsNilpotent (ρ g-1)) : g = 1 := by
  apply hρ
  simpa only [map_one] using eq_one b (ρ g) a ha hg
end LocalDensityMass.EigenbasisUnipotence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u v
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K]
local instance eigenbasisQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance eigenbasisFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance eigenbasisHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance eigenbasisFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)) := Functor.grpObjObj

/-- Explicit remaining linear endpoint for same q: a whole field-kernel point is one IF a faithful representation has an eigenbasis for that point. previous lifts supply nilpotence over
every field. The eigenbasis/faithfulness are received, not inferred from
IsReductive or centrality. This does not discharge central semisimplicity. -/
theorem quotientFieldKernelPoint_eq_one_of_eigenbasis
    {V : Type u} {idx : Type v} [AddCommGroup V] [Module K V]
    (ρ : (AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) →* Module.End K V)
    (hρ : Function.Injective ρ)
    (y : AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1)
    (b : Module.Basis idx K V) (a : idx → K) (ha : ∀ i, ρ y (b i) = a i • b i) : y = 1 := by
  obtain ⟨_,_,_,hn⟩ := L.quotientFieldKernelPoint_representation_unipotent D m hm K (Module.End K V) ρ y hy
  exact EigenbasisUnipotence.point_eq_one ρ hρ y b a ha hn

local instance eigenbasisQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance eigenbasisQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance eigenbasisFieldQAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left := (GeometricComponentModel.field_geometry (K := K) _).1
local instance eigenbasisFieldQFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := K) _).2

/-- Same true Q_K constructs its faithful finite coordinate point
representation over every field. For this representation, an explicit
eigenbasis kills any whole q_K field-kernel point. Only that eigenbasis remains
a conditional input. No faithful representation certificate is received. -/
theorem quotientFieldKernel_faithful_eigenbasis_criterion :
    ∃ s : ℕ, ∃ ρ : (AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) →* Module.End K (Fin s → K),
      Function.Injective ρ ∧
      ∀ y : AffineEtaleReduction.affine (A := K) K ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm),
        y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1 →
        (∃ b : Module.Basis (Fin s) K (Fin s → K), ∃ a : Fin s → K, ∀ i, ρ y (b i) = a i • b i) → y = 1 := by
  obtain ⟨s,jM,hj⟩ := GeometricUnitriangular.coordinate_faithful_matrices
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
  let e : Matrix (Fin s) (Fin s) K ≃ₐ[K] Module.End K (Fin s → K) := Matrix.toLinAlgEquiv'
  let ρ := e.toMonoidHom.comp jM
  have hρ : Function.Injective ρ := e.injective.comp hj
  refine ⟨s,ρ,hρ,?_⟩
  intro y hy ⟨b,a,ha⟩
  exact L.quotientFieldKernelPoint_eq_one_of_eigenbasis D m hm K ρ hρ y hy b a ha
end LocalDensityMass.BasedLattice
