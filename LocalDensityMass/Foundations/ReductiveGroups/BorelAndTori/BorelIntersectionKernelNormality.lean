import LocalDensityMass.Foundations.AffineGeometry.Points.DiagonalizableTwoPowerPoint
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelQuotientGeometry
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.ReducedBorelIntersection
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelTorusComparison
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.LaurentComultiplication
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint

/-! Every rational conjugate of the split diagonal kernel factors through
the same reduced Borel intersection. The power equation on the kernel ring makes its image in the diagonal group the unit. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  Module TauCeti WithConv
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionKernelNormality

open AffineEtaleReduction ReducedBorelIntersection

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

universe u

section Quotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) (θ : G →ₐc[k] H)

/-- Precomposition by point conjugation retains the same whole quotient algebra. -/
def conjugatedQuotient (g : WithConv (G →ₐ[k] k)) : G →ₐc[k] H :=
  θ.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom

theorem conjugatedQuotient_surjective (hθ : Function.Surjective θ)
    (g : WithConv (G →ₐ[k] k)) : Function.Surjective (conjugatedQuotient G θ g) :=
  hθ.comp (EquivLike.surjective (HopfAlgebra.pointConjugationBialgEquiv g))

theorem ker_conjugatedQuotient (hθ : Function.Surjective θ)
    (g : WithConv (G →ₐ[k] k)) :
    HopfIdeal.kerOfSurjective (conjugatedQuotient G θ g) (conjugatedQuotient_surjective G θ hθ g) =
      (HopfIdeal.kerOfSurjective θ hθ).conjugate g := by
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective]
  rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] <;> rfl

/-- Reducedness of the quotient uses the coordinate algebra. -/
theorem quotient_isReduced [_root_.IsReduced H] (hθ : Function.Surjective θ) :
    _root_.IsReduced (G ⧸ (HopfIdeal.kerOfSurjective θ hθ).toIdeal) := by
  have he : (HopfIdeal.kerOfSurjective θ hθ).toIdeal = RingHom.ker θ.toAlgHom.toRingHom := by
    ext x
    rw [RingHom.mem_ker]
    exact (HopfIdeal.mem_toIdeal.trans (HopfIdeal.mem_kerOfSurjective θ hθ))
  rw [he]
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := θ.toAlgHom) hθ
  exact isReduced_of_injective e.toRingEquiv e.injective

variable [_root_.IsReduced H] [ConnectedSpace (PrimeSpectrum H)]

/-- Every rational conjugate lies in the reduced identity component. -/
theorem reducedIdentity_le_conjugate (hθ : Function.Surjective θ) (T : HopfIdeal k G)
    (hB : ∀ B : HopfIdeal k G, HopfIdeal.IsBorelOverAlgClosed k G B →
      B ≤ HopfIdeal.kerOfSurjective θ hθ) (g : WithConv (G →ₐ[k] k)) :
    reducedIdentityHopfIdeal G T ≤ (HopfIdeal.kerOfSurjective θ hθ).conjugate g := by
  rw [← ker_conjugatedQuotient G θ hθ g]
  let t := conjugatedQuotient G θ g
  let ht := conjugatedQuotient_surjective G θ hθ g
  let D := HopfIdeal.kerOfSurjective t ht
  have hB' (B : BorelNormalizerFamily.borelsContaining G T) : B.val ≤ D := by
    dsimp only [D, t, ht]
    rw [ker_conjugatedQuotient]
    have hb := HopfIdeal.conjugate_mono g (hB (B.val.conjugate g⁻¹) (B.property.1.conjugate g⁻¹))
    simpa only [HopfIdeal.conjugate_conjugate_inv] using hb
  have hi : intersectionHopfIdeal G T ≤ D := by
    apply HopfIdeal.toIdeal_le_toIdeal.mp
    rw [intersectionHopfIdeal_toIdeal]
    exact iSup_le fun B => HopfIdeal.toIdeal_le_toIdeal.mpr (hB' B)
  let e := _root_.CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso
    (_root_.CommHopfAlgCat.ofHom t) ht
  have hc : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G D).obj :=
    (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm
      ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr inferInstance)
  have hi' := identityComponent_le_of_le hi hc
  letI : _root_.IsReduced (G ⧸ D.toIdeal) := quotient_isReduced G t ht
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [reducedIdentityHopfIdeal_toIdeal]
  exact ((Ideal.isRadical_iff_quotient_reduced D.toIdeal).mpr inferInstance).radical_le_iff.mpr
    (HopfIdeal.toIdeal_le_toIdeal.mpr hi')

end Quotient

section Diagonal

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
  [CommRing H] [HopfAlgebra k H] [_root_.IsReduced H]
  [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  {A : Over (NaiveOrthogonal.Base (A := k))} [GrpObj A]

/-- The group isomorphism to the diagonal coordinates detects the unit over
the same reduced acting ring. -/
theorem twoPower_eq_one_of_diagonal_iso (e : A ≅ affine (A := k) R) [IsMonHom e.hom]
    {L : Type u} (c : Basis L k R)
    (hΔ : ∀ i, comultiplication (A := k) R (c i) = c i ⊗ₜ[k] c i)
    (hε : ∀ i, counit (A := k) R (c i) = 1)
    (p : affine (A := k) H ⟶ A) (n : ℕ) (hp : p ^ (2 ^ n) = 1) : p = 1 := by
  let f := GroupSchemeKernel.pointHom e.hom (affine (A := k) H)
  have hpow : (p ≫ e.hom) ^ (2 ^ n) = 1 := by
    change f p ^ (2 ^ n) = 1
    rw [← map_pow, hp, map_one]
  apply (cancel_mono e.hom).mp
  rw [MonObj.one_comp]
  exact SchemeLinear.two_power_point_eq_one R c hΔ hε H (p ≫ e.hom) n hpow

variable [ConnectedSpace (PrimeSpectrum H)]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [_root_.IsReduced G] (T : HopfIdeal k G)

local notation "P" => reducedIdentityHopfIdeal G T
local notation "Q" => FiniteTypeCommHopfAlgCat.quotient G P
local notation "S" => affine (A := k) Q

/-- The whole closed ideal of the given split kernel is normal, using the
Laurent group comparison and the power bound on the universal point. -/
theorem kernel_isNormal_of_diagonal_iso
    (q : S ⟶ A) [IsMonHom q] (e : A ≅ affine (A := k) R) [IsMonHom e.hom]
    {L : Type u} (c : Basis L k R)
    (hΔ : ∀ i, comultiplication (A := k) R (c i) = c i ⊗ₜ[k] c i)
    (hε : ∀ i, counit (A := k) R (c i) = 1)
    (u : affine (A := k) H ≅ GroupSchemeKernel.object q)
    (θ : G →ₐc[k] H) (hθ : Function.Surjective θ)
    (hmap : affineMap (θ : G →ₐ[k] H) =
      u.hom ≫ GroupSchemeKernel.inclusion q ≫ BorelQuotientGeometry.inclusion G P)
    (hB : ∀ B : HopfIdeal k G, HopfIdeal.IsBorelOverAlgClosed k G B →
      B ≤ HopfIdeal.kerOfSurjective θ hθ)
    (n : ℕ) (hpow : (affineMap (θ : G →ₐ[k] H)) ^ (2 ^ n) = 1) :
    (HopfIdeal.kerOfSurjective θ hθ).IsNormal := by
  letI := quotient_isReduced G θ hθ
  apply HopfIdeal.isNormal_of_forall_le_conjugate
  intro g
  let t := conjugatedQuotient G θ g
  let ht := conjugatedQuotient_surjective G θ hθ g
  rw [← ker_conjugatedQuotient G θ hθ g]
  have hP : P ≤ HopfIdeal.kerOfSurjective t ht := by
    rw [show HopfIdeal.kerOfSurjective t ht =
      (HopfIdeal.kerOfSurjective θ hθ).conjugate g from ker_conjugatedQuotient G θ hθ g]
    exact reducedIdentity_le_conjugate G θ hθ T hB g
  let zeroOnP : ∀ x ∈ (P).toIdeal, (t : G →ₐ[k] H) x = 0 := fun x hx =>
    (HopfIdeal.mem_kerOfSurjective t ht).mp (hP (HopfIdeal.mem_toIdeal.mp hx))
  let a : Q →ₐ[k] H := Ideal.Quotient.liftₐ (P).toIdeal (t : G →ₐ[k] H) zeroOnP
  let p := affineMap a
  let i := BorelQuotientGeometry.inclusion G P
  have hi : p ≫ i = affineMap (t : G →ₐ[k] H) := by
    change affineMap a ≫ affineMap (Ideal.Quotient.mkₐ k (P).toIdeal) = _
    calc
      _ = affineMap (a.comp (Ideal.Quotient.mkₐ k (P).toIdeal)) := (affineMap_comp _ _).symm
      _ = affineMap (t : G →ₐ[k] H) :=
        congrArg (fun f : G →ₐ[k] H => affineMap f)
          (Ideal.Quotient.liftₐ_comp (P).toIdeal (t : G →ₐ[k] H) zeroOnP)
  let conv := BorelTorusComparison.pointsEquiv (K := k) G H
  have hread (b : G →ₐ[k] H) : conv (WithConv.toConv b) = affineMap b := by
    apply conv.symm.injective
    rw [MulEquiv.symm_apply_apply, BorelTorusComparison.pointsEquiv_symm_affineMap]
  let v := conv (AlgHom.mapValue (H := G) (Algebra.ofId k H) g)
  have hconj : affineMap (t : G →ₐ[k] H) =
      v * affineMap (θ : G →ₐ[k] H) * v⁻¹ := by
    rw [← hread (t : G →ₐ[k] H)]
    change conv (BialgHom.mapDomain (A := H)
      (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom (WithConv.toConv (θ : G →ₐ[k] H))) = _
    rw [HopfAlgebra.mapDomain_pointConjugationBialgEquiv, map_mul, map_mul, map_inv,
      hread (θ : G →ₐ[k] H)]
  have htPow : (affineMap (t : G →ₐ[k] H)) ^ (2 ^ n) = 1 := by
    rw [hconj, ← MulAut.conj_apply, ← map_pow, hpow, map_one]
  letI : IsMonHom i := BorelQuotientGeometry.inclusion_isMonHom G P
  letI : Mono i := BorelQuotientGeometry.inclusion_mono G P
  have hpPow : p ^ (2 ^ n) = 1 := by
    let f := GroupSchemeKernel.pointHom i (affine (A := k) H)
    apply (cancel_mono i).mp
    change f (p ^ (2 ^ n)) = f 1
    rw [map_pow, map_one]
    change (p ≫ i) ^ (2 ^ n) = 1
    rw [hi]
    exact htPow
  have hqPow : (p ≫ q) ^ (2 ^ n) = 1 := by
    let f := GroupSchemeKernel.pointHom q (affine (A := k) H)
    change f p ^ (2 ^ n) = 1
    rw [← map_pow, hpPow, map_one]
  have hq := twoPower_eq_one_of_diagonal_iso e c hΔ hε (p ≫ q) n hqPow
  let w := GroupSchemeKernel.lift q p hq ≫ u.inv
  have hw : w ≫ affineMap (θ : G →ₐ[k] H) = affineMap (t : G →ₐ[k] H) := by
    dsimp only [w]
    rw [hmap, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      GroupSchemeKernel.lift_inclusion]
    exact hi
  have hcoeff := congrArg (coordinates G) hw
  rw [← affineMap_coordinates H w, coordinates_comp, coordinates_affineMap,
    coordinates_affineMap] at hcoeff
  intro x hx
  have hz := (HopfIdeal.mem_kerOfSurjective θ hθ).mp hx
  apply (HopfIdeal.mem_kerOfSurjective t ht).mpr
  change (t : G →ₐ[k] H) x = 0
  rw [← hcoeff, AlgHom.comp_apply]
  change coordinates H w (θ x) = 0
  rw [hz, map_zero]

end Diagonal

section LaurentKernel

universe v

variable {k : Type u} {L : Type v} [Field k] [CommGroup L]

private theorem laurent_basis_comul (l : L) :
    Bialgebra.comulAlgHom k (MonoidAlgebra k L) (MonoidAlgebra.basis L k l) =
      MonoidAlgebra.basis L k l ⊗ₜ[k] MonoidAlgebra.basis L k l := by
  change CoalgebraStruct.comul (R := k) (MonoidAlgebra.single l (1 : k)) =
    MonoidAlgebra.single l (1 : k) ⊗ₜ[k] MonoidAlgebra.single l (1 : k)
  rw [MonoidAlgebra.comul_single]
  simp

private theorem laurent_basis_counit (l : L) :
    Bialgebra.counitAlgHom k (MonoidAlgebra k L) (MonoidAlgebra.basis L k l) = 1 := by
  change CoalgebraStruct.counit (R := k) (MonoidAlgebra.single l (1 : k)) = 1
  rw [MonoidAlgebra.counit_single]
  simp

variable [IsAlgClosed k] [CharP k 2]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) (P : HopfIdeal k G)

local notation "Q" => affine (A := k) (FiniteTypeCommHopfAlgCat.quotient G P)
local notation "Lattice" m:max => Multiplicative (Fin m → ℤ)
local notation "Laurent" m:max => MonoidAlgebra k (Lattice m)

local instance quotientAffine : IsAffine (Q).left := BorelQuotientGeometry.isAffine G P
local instance quotientFinite : LocallyOfFiniteType (Q).hom := BorelQuotientGeometry.locallyOfFiniteType G P
local instance quotientCoordinateGroup :
    GrpObj (affine (A := k) (NaiveOrthogonal.globalRing Q)) :=
  AffineCoordinateModel.coordinateGroup k Q
local instance quotientCoordinateFinite : Algebra.FiniteType k (NaiveOrthogonal.globalRing Q) :=
  AffineCoordinateModel.coordinateFinite k Q
local instance scalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance triangularGroup (n : ℕ) : GrpObj (Unitriangular.object k n) :=
  Unitriangular.groupObject k n

/-- One triangular coordinate choice supplies the projection, its section,
the Laurent group comparison and the closed embedding of the same whole kernel. -/
theorem exists_diagonalKernel_laurent_group (hP : HopfIdeal.IsBorelCandidate k G P) :
    ∃ (n m : ℕ) (E : Over (NaiveOrthogonal.Base (A := k))) (eGroup : GrpObj E)
      (lGroup : GrpObj (affine (A := k) (Laurent m))),
      letI := eGroup
      letI := lGroup
      ∃ (q : Q ⟶ E) (hq : IsMonHom q),
        letI := hq
        letI := GroupSchemeKernel.groupObject q
        ∃ (e : E ≅ affine (A := k) (Laurent m)) (s : E ⟶ Q)
          (f : GroupSchemeKernel.object q ⟶ Unitriangular.object k n),
          IsMonHom e.hom ∧ IsMonHom s ∧ s ≫ q = 𝟙 E ∧
          IsMonHom f ∧ IsClosedImmersion f.left ∧
          (∀ l, comultiplication (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) =
            MonoidAlgebra.basis (Lattice m) k l ⊗ₜ[k] MonoidAlgebra.basis (Lattice m) k l) ∧
          (∀ l, counit (A := k) (Laurent m) (MonoidAlgebra.basis (Lattice m) k l) = 1) := by
  letI := BorelQuotientGeometry.smooth hP
  letI := BorelQuotientGeometry.connectedSpace hP
  letI := BorelQuotientGeometry.points_isSolvable hP
  obtain ⟨n, c, ht, σ, hσm, _, _, hσ⟩ := BorelQuotientGeometry.exists_torus_section G P hP
  let b := AffineFiniteCoordinate.basis (k := k) (NaiveOrthogonal.globalRing Q)
  let ρ := SchemeLinear.coordinateRepresentation k Q
  let χ := TriangularCharacters.character Q b c ρ ht
  letI : ∀ i, IsMonHom (χ i) := TriangularCharacters.character_isMonHom Q b c ρ ht
  letI := UnitCharacterImage.group Q χ
  letI : IsDomain (UnitCharacterImage.algebra Q χ) := GenericTorusSection.algebra_isDomain Q c ht
  letI := UnitCharacterImage.laurentGroup Q χ
  let q := UnitCharacterImage.projection Q χ
  letI : IsMonHom q := UnitCharacterImage.projection_group Q χ
  let e := UnitCharacterImage.laurentSchemeIso Q χ
  let s := e.hom ≫ σ
  letI : IsMonHom e.hom := (UnitCharacterImage.laurentSchemeIso_groups Q χ).1
  letI := hσm
  have hs : s ≫ q = 𝟙 _ := by
    have hσ' : σ ≫ q = e.inv := hσ
    dsimp only [s]
    rw [Category.assoc, hσ', Iso.hom_inv_id]
  letI : IsClosedImmersion ρ.morphism.left := SchemeLinear.coordinateRepresentation_closed Q
  obtain ⟨_, f, _, _, _, _, _, hfc, hfm, _, _⟩ :=
    TriangularCharacters.image_kernel_closed_factor Q b c ρ ht
  refine ⟨n, UnitCharacterImage.latticeRank Q χ, _, inferInstance, inferInstance,
    q, inferInstance, e, s, f, inferInstance, ?_, hs, hfm, hfc, ?_, ?_⟩
  · change IsMonHom (e.hom ≫ σ)
    infer_instance
  · intro l
    rw [LaurentComultiplication.laurent_hΔ Q χ]
    exact laurent_basis_comul (k := k) l
  · intro l
    rw [LaurentComultiplication.laurent_counit Q χ]
    exact laurent_basis_counit (k := k) l

end LaurentKernel

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.BorelIntersectionKernelNormality
