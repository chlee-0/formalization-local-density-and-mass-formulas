import LocalDensityMass.Foundations.CotangentTheory.IdentityConormalNeighborhood

/-! Conormal localization for the further residue extension. The
selected first-order classes become a basis of that extension's conormal;
full ideal generation and divided smoothness remain separate obligations. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalizedConormalExtension
universe u v w
variable {k : Type u} [CommRing k] {T : Type v} [CommRing T] [Algebra k T]
variable (P : Algebra.Extension.{w} k T) (v : P.Ring)

abbrev Target := Localization.Away (algebraMap P.Ring T v)
abbrev Ring := Localization.Away v

local instance localizedTargetRing : CommRing (Target P v) := inferInstanceAs
  (CommRing (Localization.Away (algebraMap P.Ring T v)))
local instance localizedTargetAlgebra : Algebra T (Target P v) := inferInstanceAs
  (Algebra T (Localization.Away (algebraMap P.Ring T v)))
local instance localizedTargetAway : IsLocalization.Away (algebraMap P.Ring T v) (Target P v) :=
  inferInstanceAs (IsLocalization.Away (algebraMap P.Ring T v) (Localization.Away (algebraMap P.Ring T v)))

/-- The map between the two principal localizations. -/
def point : Ring P v →ₐ[k] Target P v where
  __ := IsLocalization.Away.map (Ring P v) (Target P v) (algebraMap P.Ring T) v
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply k P.Ring (Ring P v)]
    change IsLocalization.Away.map (Ring P v) (Target P v) (algebraMap P.Ring T) v
      (algebraMap P.Ring (Ring P v) (algebraMap k P.Ring x)) = _
    simp only [IsLocalization.Away.map, IsLocalization.map_eq]
    rw [← IsScalarTower.algebraMap_apply k P.Ring T,
      ← IsScalarTower.algebraMap_apply k T (Target P v)]

theorem point_apply (x : P.Ring) :
    point P v (algebraMap P.Ring (Ring P v) x) =
      algebraMap T (Target P v) (algebraMap P.Ring T x) := by
  change IsLocalization.Away.map (Ring P v) (Target P v) (algebraMap P.Ring T) v _ = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq]

theorem point_surjective : Function.Surjective (point P v) := by
  exact IsLocalization.map_surjective_of_surjective (Submonoid.powers v)
    (Ring P v) (Target P v) P.algebraMap_surjective

/-- This is the localized surjective extension, not a supplied witness. -/
def extension : Algebra.Extension k (Target P v) :=
  Algebra.Extension.ofSurjective (point P v) (point_surjective P v)

/-- Its entire kernel is the localized old kernel. -/
theorem kernel : (extension P v).ker = P.ker.map (algebraMap P.Ring (Ring P v)) :=
  LocalizedCenterRelations.kernel_eq_map (algebraMap P.Ring T) v
    (Ring P v) (Target P v) (point P v).toRingHom (point_apply P v)

/-- The coefficient map is a homomorphism of the same extensions. -/
def hom : P.Hom (extension P v) where
  toRingHom := algebraMap P.Ring (Ring P v)
  toRingHom_algebraMap x := by
    change algebraMap P.Ring (Ring P v) (algebraMap k P.Ring x) = algebraMap k (Ring P v) x
    exact (IsScalarTower.algebraMap_apply k P.Ring (Ring P v) x).symm
  algebraMap_toRingHom x := point_apply P v x

/-- The real conormal coefficient map. -/
def conormalMap : P.Cotangent →ₗ[T] (extension P v).Cotangent :=
  Algebra.Extension.Cotangent.map (hom P v)

theorem conormalMap_mk (x : P.ker) :
    conormalMap P v (Algebra.Extension.Cotangent.mk x) =
      Algebra.Extension.Cotangent.mk
        ⟨algebraMap P.Ring (Ring P v) x, by
          change point P v (algebraMap P.Ring (Ring P v) x) = 0
          rw [point_apply, x.property, map_zero]⟩ := rfl

/-- Denominator clearing in the kernel and its square proves conormal
localization, without a smoothness, flatness or domain premise. -/
theorem conormalMap_isLocalized :
    IsLocalizedModule (Submonoid.powers (algebraMap P.Ring T v)) (conormalMap P v) := by
  let Q := extension P v
  letI : Algebra (Ring P v) (Target P v) := Q.algebra₂
  refine ⟨?_, ?_, ?_⟩
  · exact (isLocalizedModule_id (Submonoid.powers (algebraMap P.Ring T v)) Q.Cotangent
      (Target P v)).map_units
  · intro y
    obtain ⟨z, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
    have hz : z.val ∈ P.ker.map (algebraMap P.Ring (Ring P v)) := (kernel P v) ▸ z.property
    obtain ⟨⟨b, s⟩, hb⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers v) (Ring P v)).mp hz
    obtain ⟨j, hj⟩ := s.property
    refine ⟨⟨Algebra.Extension.Cotangent.mk b,
      ⟨(algebraMap P.Ring T v) ^ j, j, rfl⟩⟩, ?_⟩
    change (algebraMap P.Ring T v) ^ j • Algebra.Extension.Cotangent.mk z =
      conormalMap P v (Algebra.Extension.Cotangent.mk b)
    rw [← map_pow]
    change algebraMap T (Target P v) (algebraMap P.Ring T (v ^ j)) •
      Algebra.Extension.Cotangent.mk z = _
    rw [← point_apply]
    change algebraMap P.Ring (Ring P v) (v ^ j) • Algebra.Extension.Cotangent.mk z = _
    let r : Q.Ring := algebraMap P.Ring (Ring P v) (v ^ j)
    have hsm : r • Algebra.Extension.Cotangent.mk z =
        Algebra.Extension.Cotangent.mk (r • z : Q.ker) :=
      ((Algebra.Extension.Cotangent.mk (P := Q)).map_smul r z).symm
    refine hsm.trans ?_
    rw [conormalMap_mk]
    congr 1
    apply Subtype.ext
    have hval : ((r • z : Q.ker) : Q.Ring) = r * (z : Q.Ring) := rfl
    let denominator : Q.Ring := algebraMap P.Ring (Ring P v) (s : P.Ring)
    let coefficient : Q.Ring := algebraMap P.Ring (Ring P v) (b : P.Ring)
    have hs : r = denominator := congrArg (algebraMap P.Ring (Ring P v)) hj
    have hb' : (z : Q.Ring) * denominator = coefficient := hb
    exact hval.trans (((mul_comm r (z : Q.Ring)).trans
      (congrArg (fun a : Q.Ring => (z : Q.Ring) * a) hs)).trans hb')
  · intro x y h
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
    obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
    rw [conormalMap_mk, conormalMap_mk,
      Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem] at h
    change algebraMap P.Ring (Ring P v) x.val - algebraMap P.Ring (Ring P v) y.val ∈ Q.ker ^ 2 at h
    have hpower : Q.ker ^ 2 = (P.ker ^ 2).map (algebraMap P.Ring (Ring P v)) :=
      (congrArg (fun I : Ideal (Ring P v) => I ^ 2) (kernel P v)).trans
        (Ideal.map_pow (algebraMap P.Ring (Ring P v)) P.ker 2).symm
    have hmem : algebraMap P.Ring (Ring P v) (x.val - y.val) ∈
        (P.ker ^ 2).map (algebraMap P.Ring (Ring P v)) := by
      have h' := (congrArg (fun I : Ideal (Ring P v) =>
        algebraMap P.Ring (Ring P v) x.val - algebraMap P.Ring (Ring P v) y.val ∈ I)
        hpower).mp h
      simpa only [map_sub] using h'
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers v)] at hmem
    obtain ⟨b, ⟨j, rfl⟩, hb⟩ := hmem
    refine ⟨⟨(algebraMap P.Ring T v) ^ j, j, rfl⟩, ?_⟩
    change (algebraMap P.Ring T v) ^ j • Algebra.Extension.Cotangent.mk x =
      (algebraMap P.Ring T v) ^ j • Algebra.Extension.Cotangent.mk y
    rw [← map_pow, algebraMap_smul,
      algebraMap_smul, ← (Algebra.Extension.Cotangent.mk (P := P)).map_smul,
      ← (Algebra.Extension.Cotangent.mk (P := P)).map_smul,
      Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem]
    simpa only [SetLike.val_smul, smul_eq_mul, ← mul_sub] using hb

/-- The new-extension conormal is the localized conormal. -/
def conormalEquiv :
    LocalizedModule (Submonoid.powers (algebraMap P.Ring T v)) P.Cotangent ≃ₗ[Target P v]
      (extension P v).Cotangent := by
  letI := conormalMap_isLocalized P v
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers (algebraMap P.Ring T v))
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap P.Ring T v)) P.Cotangent)
    (conormalMap P v)).extendScalarsOfIsLocalization
      (Submonoid.powers (algebraMap P.Ring T v)) (Target P v)

theorem conormalEquiv_mk (x : P.Cotangent) :
    conormalEquiv P v (LocalizedModule.mkLinearMap _ P.Cotangent x) = conormalMap P v x := by
  letI := conormalMap_isLocalized P v
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers (algebraMap P.Ring T v))
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap P.Ring T v)) P.Cotangent)
    (conormalMap P v) x

/-- Transfer a selected-family basis to the new conormal,
allowing an explicitly proved equality of the center localization elements. -/
theorem selected_basis_of_eq (f : T) (hf : f = algebraMap P.Ring T v)
    {ι : Type*} (w : ι → P.Cotangent)
    (b : Module.Basis ι (Localization.Away f) (LocalizedModule (Submonoid.powers f) P.Cotangent))
    (hb : ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers f) P.Cotangent (w i)) :
    ∃ b' : Module.Basis ι (Target P v) (extension P v).Cotangent,
      ∀ i, b' i = conormalMap P v (w i) := by
  subst f
  refine ⟨b.map (conormalEquiv P v), ?_⟩
  intro i
  rw [Module.Basis.map_apply, hb, conormalEquiv_mk]

/-- The localized generator class retains its differential. -/
theorem conormalMap_d (x : P.ker) :
    (extension P v).cotangentComplex (conormalMap P v (Algebra.Extension.Cotangent.mk x)) =
      1 ⊗ₜ[(extension P v).Ring]
        KaehlerDifferential.D k (extension P v).Ring (algebraMap P.Ring (Ring P v) x) := by
  rw [conormalMap_mk, Algebra.Extension.cotangentComplex_mk]

end LocalDensityMass.LocalizedConormalExtension

namespace LocalDensityMass.IdentityJacobianChart.Center
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
variable [CategoryTheory.GrpObj (affine (A := A) B)]
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {N s : ℕ} (G : Algebra.Generators A B (Fin N))
  (a : Fin s ↪ Fin (equations G).1) (c : Fin s ↪ Fin N)
variable (k : Type u) [Field k] [Algebra A k]
@[reducible] def conormalExtensionClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def conormalExtensionClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def conormalExtensionClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def conormalExtensionClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance conormalExtensionClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def conormalExtensionQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def conormalExtensionAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def conormalExtensionCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def conormalExtensionCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def conormalExtensionCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def conormalExtensionCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule


/-- The reduced extra localizing element has exactly the same center value. -/
theorem reducedElement_point (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    algebraMap (residueCenterExtension G a c k hk).Ring (Localized G a c k (AlgebraicClosure k))
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u) =
      ambientCoordinates G a c k (AlgebraicClosure k) u := by
  letI : Algebra B (Localized G a c k (AlgebraicClosure k)) :=
    (point G a c k (AlgebraicClosure k)).toAlgebra
  letI : SMul B (Localized G a c k (AlgebraicClosure k)) := Algebra.toSMul
  letI : IsScalarTower A B (Localized G a c k (AlgebraicClosure k)) := IsScalarTower.of_algHom _
  letI : Algebra (Ambient G a c) (Localized G a c k (AlgebraicClosure k)) :=
    (ambientPoint G a c _ (minor_unit G a c k (AlgebraicClosure k))).toAlgebra
  letI : IsScalarTower A (Ambient G a c) (Localized G a c k (AlgebraicClosure k)) := IsScalarTower.of_algHom _
  exact SpecialFiberConormal.point_includeRight A k (Ambient G a c) _ u

abbrev localResidueExtension (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :=
  LocalizedConormalExtension.extension (residueCenterExtension G a c k hk)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)

variable [Algebra.FiniteType A B] [Fintype k]

omit [Algebra.FiniteType A B] [Fintype k] in
/-- The further residue ambient is smooth by localization. -/
theorem localResidueAmbient_smooth (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    Algebra.Smooth k (localResidueExtension G a c k hk u).Ring := by
  change Algebra.Smooth k (Localization.Away
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u))
  letI := specialFiber_smooth G a c k
  letI : Algebra.Smooth (k ⊗[A] Ambient G a c)
      (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) :=
    Algebra.Smooth.of_isLocalization_Away
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
  exact Algebra.Smooth.comp k (k ⊗[A] Ambient G a c) _

/-- The further center is smooth, with its localization element identified. -/
theorem localResidueCenter_smooth (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    Algebra.Smooth k
      (LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) := by
  have h := coordinateCenter_smooth G a c k u
  dsimp only [CoordinateCenter] at h
  rw [← reducedElement_point G a c k hk u] at h
  exact h

variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Concrete selected basis of the further residue extension conormal,
with derived identity compatibility and old-generator class laws. -/
def LocalResidueNeighborhood (hk : Function.Surjective (algebraMap A k)) : Prop :=
  ∃ u : Ambient G a c, IsUnit (chartCounit G a c hε u) ∧
    ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε ∧
    Algebra.Smooth k (localResidueExtension G a c k hk u).Ring ∧
    Algebra.Smooth k (LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) ∧
    Function.Surjective (LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) ∧
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ b : Module.Basis (Fin d)
      (LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u))
      (localResidueExtension G a c k hk u).Cotangent,
      ∀ i, centerGenerators G a c k (j i) ∈ integralIdeal G a c k (AlgebraicClosure k) ∧
        b i = LocalizedConormalExtension.conormalMap (residueCenterExtension G a c k hk)
          (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
          (residueConormalGenerators G a c k hk (j i))

theorem localResidueNeighborhood_exists (hk : Function.Surjective (algebraMap A k))
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    LocalResidueNeighborhood G a c k hε hk := by
  obtain ⟨u, h, hu, d, j, b, hb⟩ := exists_identityConormal_basis G a c k hε hk hreflect
  obtain ⟨b', hb'⟩ := LocalizedConormalExtension.selected_basis_of_eq
    (residueCenterExtension G a c k hk)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
    (ambientCoordinates G a c k (AlgebraicClosure k) u)
    (reducedElement_point G a c k hk u).symm
    (fun i => residueConormalGenerators G a c k hk (j i)) b (fun i => (hb i).2)
  exact ⟨u, hu, h, localResidueAmbient_smooth G a c k hk u,
    localResidueCenter_smooth G a c k hk u,
    LocalizedConormalExtension.point_surjective _ _, d, j, b', fun i => ⟨(hb i).1, hb' i⟩⟩

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives a selected basis of the further
residue extension conormal, retaining the additional unit integral counit and
localized classes of the same selected integral center generators. -/
theorem geometricDilatationStage_localResidueConormalBasis
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B := L.geometricDilatationStage D m
    let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
    letI : CommRing T := Ideal.Quotient.commRing _
    letI : SMul T T := ⟨(· * ·)⟩
    letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
    letI : Module T T := Semiring.toModule
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1),
      ∃ hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c))),
        Center.LocalResidueNeighborhood G a c κ hε D.reduction_surjective := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := L.geometricDilatationStage D m
  let T := DescendedCenterRing (A := A) B.carrier κ (AlgebraicClosure κ)
  letI : CommRing T := Ideal.Quotient.commRing _
  letI : SMul T T := ⟨(· * ·)⟩
  letI : DistribMulAction T T := (Semiring.toModule : Module T T).toDistribMulAction
  letI : Module T T := Semiring.toModule
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hε, _⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  have hreflect : ∀ x : A, algebraMap A κ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq, ← D.reduction_kernel]
    exact hx
  exact ⟨r, a, c, hε, Center.localResidueNeighborhood_exists G a c κ hε
    D.reduction_surjective hreflect⟩

end LocalDensityMass.BasedLattice
