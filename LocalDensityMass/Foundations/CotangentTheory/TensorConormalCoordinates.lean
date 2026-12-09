import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ResidueChartLocalization

noncomputable section

namespace LocalDensityMass.ConormalEquivalence
open Algebra
universe u v w
variable {k : Type u} {T : Type v} {S : Type w}
  [CommRing k] [CommRing T] [CommRing S] [Algebra k T] [Algebra k S]
variable (P : Extension k T) (Q : Extension k S)
  (e : P.Ring ≃ₐ[k] Q.Ring) (c : T ≃ₐ[k] S)
  (hc : ∀ x, algebraMap Q.Ring S (e x) = c (algebraMap P.Ring T x))

variable [Algebra T S] [Algebra S T]
  (hf : algebraMap T S = c.toRingHom) (hb : algebraMap S T = c.symm.toRingHom)

/-- The commuting ring equivalences induce maps of the extensions. -/
def forwardHom : P.Hom Q where
  toRingHom := e.toRingHom
  toRingHom_algebraMap x := e.commutes x
  algebraMap_toRingHom x := by
    change algebraMap Q.Ring S (e x) = algebraMap T S (algebraMap P.Ring T x)
    rw [hf]
    exact hc x

def backwardHom : Q.Hom P where
  toRingHom := e.symm.toRingHom
  toRingHom_algebraMap x := by
    change e.symm (algebraMap k Q.Ring x) = algebraMap k P.Ring x
    exact e.symm.commutes x
  algebraMap_toRingHom x := by
    rw [hb]
    change algebraMap P.Ring T (e.symm x) = c.symm (algebraMap Q.Ring S x)
    apply c.injective
    rw [c.apply_symm_apply, ← hc, e.apply_symm_apply]

/-- The real conormal map, linear for the transported center scalars. -/
def map : P.Cotangent →ₗ[T] Q.Cotangent :=
  Extension.Cotangent.map (forwardHom P Q e c hc hf)

def inverseMap : Q.Cotangent →ₗ[S] P.Cotangent :=
  Extension.Cotangent.map (backwardHom P Q e c hc hb)

omit [Algebra S T] in
theorem map_mk (x : P.ker) : map P Q e c hc hf (Extension.Cotangent.mk x) =
    Extension.Cotangent.mk ⟨e x, by
      change algebraMap Q.Ring S (e x) = 0
      rw [hc, x.property, map_zero]⟩ := rfl

theorem inverseMap_map (x : P.Cotangent) :
    inverseMap P Q e c hc hb (map P Q e c hc hf x) = x := by
  obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective x
  rw [map_mk]
  change Extension.Cotangent.mk ⟨e.symm (e x), _⟩ = Extension.Cotangent.mk x
  congr 1
  exact Subtype.ext (e.symm_apply_apply x)

theorem map_inverseMap (x : Q.Cotangent) :
    map P Q e c hc hf (inverseMap P Q e c hc hb x) = x := by
  obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective x
  change Extension.Cotangent.mk ⟨e (e.symm x), _⟩ = Extension.Cotangent.mk x
  congr 1
  exact Subtype.ext (e.apply_symm_apply x)

/-- No smoothness or domain hypothesis is needed for conormal transport. -/
def equiv : P.Cotangent ≃ₗ[T] Q.Cotangent :=
  LinearEquiv.ofBijective (map P Q e c hc hf)
    ⟨Function.LeftInverse.injective (inverseMap_map P Q e c hc hf hb),
      Function.RightInverse.surjective (map_inverseMap P Q e c hc hf hb)⟩

theorem equiv_mk (x : P.ker) : equiv P Q e c hc hf hb (Extension.Cotangent.mk x) =
    Extension.Cotangent.mk ⟨e x, by
      change algebraMap Q.Ring S (e x) = 0
      rw [hc, x.property, map_zero]⟩ := map_mk P Q e c hc hf x

/-- A basis transports to the new center, with its vectors retained. -/
def basis {ι : Type*} (b : Module.Basis ι T P.Cotangent) : Module.Basis ι S Q.Cotangent :=
  (b.map (equiv P Q e c hc hf hb)).mapCoeffs c.toRingEquiv
    (fun r x => by change c.toRingHom r • x = r • x; rw [← hf]; exact algebraMap_smul S r x)

theorem basis_apply {ι : Type*} (b : Module.Basis ι T P.Cotangent) (i : ι) :
    basis P Q e c hc hf hb b i = equiv P Q e c hc hf hb (b i) := by
  rw [basis, Module.Basis.mapCoeffs_apply, Module.Basis.map_apply]

end LocalDensityMass.ConormalEquivalence

open scoped TensorProduct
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
@[reducible] def tensorConormalClosureAlgebra : Algebra A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebra
@[reducible] def tensorConormalClosureAlgebraK : Algebra k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureAlgebraK
@[reducible] def tensorConormalClosureSMulA : SMul A (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulA
@[reducible] def tensorConormalClosureSMulk : SMul k (AlgebraicClosure k) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.closureSMulk
local instance tensorConormalClosureTower : IsScalarTower A k (AlgebraicClosure k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[reducible] def tensorConormalQuotientCommRing : CommRing (Quotient G a) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing G a
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.quotientCommRing
@[reducible] def tensorConormalAmbientCommRing : CommRing (Ambient G a c) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing G a c
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.ambientCommRing
@[reducible] def tensorConormalCenterCommRing : CommRing (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerCommRing
@[reducible] def tensorConormalCenterSMul : SMul (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerSMul
@[reducible] def tensorConormalCenterDistrib : DistribMulAction
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerDistrib
@[reducible] def tensorConormalCenterModule : Module (DescendedCenterRing (A := A) B k (AlgebraicClosure k))
    (DescendedCenterRing (A := A) B k (AlgebraicClosure k)) :=
  LocalDensityMass.IdentityJacobianChart.Canonical.centerModule B k
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Canonical.centerModule

@[reducible] def tensorConormalCoordinateRing (u : Ambient G a c) :
    CommRing (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateRing
@[reducible] def tensorConormalCoordinateAmbientAlgebra (u : Ambient G a c) :
    Algebra (Ambient G a c) (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra G a c u
attribute [local instance]
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAmbientAlgebra
@[reducible] def tensorConormalCoordinateAlgebra (u : Ambient G a c) :
    Algebra A (CoordinateAmbient G a c u) :=
  LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra G a c u
attribute [local instance] LocalDensityMass.IdentityJacobianChart.Center.canonicalCoordinateAlgebra
local instance tensorConormalCoordinateTower (u : Ambient G a c) :
    IsScalarTower A k (k ⊗[A] CoordinateAmbient G a c u) :=
  TensorProduct.isScalarTower_left
local instance tensorConormalResidueAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) : Algebra (k ⊗[A] Ambient G a c) (localResidueExtension G a c k hk u).Ring :=
  inferInstanceAs (Algebra (k ⊗[A] Ambient G a c)
    (Localization.Away (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))

/-- The canonical scalar-changed coordinate point defines the extension. -/
def tensorCenterExtension (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    Algebra.Extension k (CoordinateCenter G a c k u) :=
  Algebra.Extension.ofSurjective (changedResiduePoint G a c k hk u)
    (changedResiduePoint_surjective G a c k hk u)

def tensorConormalForwardAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) :
    Algebra (LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) (CoordinateCenter G a c k u) :=
  (residueCenterEquiv G a c k hk u).toRingHom.toAlgebra
def tensorConormalBackwardAlgebra (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) :
    Algebra (CoordinateCenter G a c k u)
      (LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)) :=
  (residueCenterEquiv G a c k hk u).symm.toRingHom.toAlgebra
/-- Conormal equivalence through the constructed residue ring and center maps. -/
def tensorConormalEquiv (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    letI := tensorConormalForwardAlgebra G a c k hk u
    (localResidueExtension G a c k hk u).Cotangent ≃ₗ[
      LocalizedConormalExtension.Target (residueCenterExtension G a c k hk)
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)]
      (tensorCenterExtension G a c k hk u).Cotangent := by
  letI := tensorConormalForwardAlgebra G a c k hk u
  letI := tensorConormalBackwardAlgebra G a c k hk u
  exact ConormalEquivalence.equiv (localResidueExtension G a c k hk u)
    (tensorCenterExtension G a c k hk u) (residueLocalizationEquiv G a c k hk u)
    ((residueCenterEquiv G a c k hk u).restrictScalars k)
    (changedResiduePoint_equiv G a c k hk u) rfl rfl

/-- The same integral generator gives its class in the tensor extension. -/
theorem tensorCenterGenerator_mem (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (i : Fin (centerGeneratorCount G a c k)) :
    (1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
      (centerGenerators G a c k i)) ∈ (tensorCenterExtension G a c k hk u).ker := by
  have hg : residueCenterGenerators G a c k i ∈ (residueCenterExtension G a c k hk).ker :=
    (residueCenterGenerators_span G a c k hk).le (Ideal.subset_span ⟨i, rfl⟩)
  change changedResiduePoint G a c k hk u _ = 0
  rw [← residueLocalizationEquiv_apply G a c k hk u, changedResiduePoint_equiv]
  change residueCenterEquiv G a c k hk u
    (LocalizedConormalExtension.point (residueCenterExtension G a c k hk)
      (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
      (algebraMap (residueCenterExtension G a c k hk).Ring _
        (residueCenterGenerators G a c k i))) = 0
  have hp := LocalizedConormalExtension.point_apply (residueCenterExtension G a c k hk)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
    (residueCenterGenerators G a c k i)
  refine (congrArg (residueCenterEquiv G a c k hk u) hp).trans ?_
  have hz : algebraMap (residueCenterExtension G a c k hk).Ring
      (Localized G a c k (AlgebraicClosure k))
      (residueCenterGenerators G a c k i) = 0 := hg
  exact (congrArg (fun x => residueCenterEquiv G a c k hk u
    (algebraMap _ _ x)) hz).trans (by rw [map_zero, map_zero])

def tensorConormalGenerators (hk : Function.Surjective (algebraMap A k)) (u : Ambient G a c) :
    Fin (centerGeneratorCount G a c k) → (tensorCenterExtension G a c k hk u).Cotangent :=
  fun i => Algebra.Extension.Cotangent.mk
    ⟨1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
      (centerGenerators G a c k i), tensorCenterGenerator_mem G a c k hk u i⟩

/-- Transport retains the literal reduced integral generator, not merely its span. -/
theorem tensorConormalEquiv_generator (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (i : Fin (centerGeneratorCount G a c k)) :
    tensorConormalEquiv G a c k hk u
      (LocalizedConormalExtension.conormalMap (residueCenterExtension G a c k hk)
        (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)
        (residueConormalGenerators G a c k hk i)) = tensorConormalGenerators G a c k hk u i := by
  letI := tensorConormalForwardAlgebra G a c k hk u
  letI := tensorConormalBackwardAlgebra G a c k hk u
  let g : (residueCenterExtension G a c k hk).ker :=
    ⟨residueCenterGenerators G a c k i,
      (residueCenterGenerators_span G a c k hk).le (Ideal.subset_span ⟨i, rfl⟩)⟩
  have hm := LocalizedConormalExtension.conormalMap_mk (residueCenterExtension G a c k hk)
    (algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u) g
  refine (congrArg (tensorConormalEquiv G a c k hk u) hm).trans ?_
  letI : Algebra (residueCenterExtension G a c k hk).Ring
      (localResidueExtension G a c k hk u).Ring :=
    inferInstanceAs (Algebra (residueCenterExtension G a c k hk).Ring
      (Localization.Away (show (residueCenterExtension G a c k hk).Ring from
        algebraMap (Ambient G a c) (k ⊗[A] Ambient G a c) u)))
  change Algebra.Extension.Cotangent.mk (P := tensorCenterExtension G a c k hk u)
    ⟨residueLocalizationEquiv G a c k hk u
      (algebraMap (residueCenterExtension G a c k hk).Ring
        (localResidueExtension G a c k hk u).Ring g), _⟩ =
    Algebra.Extension.Cotangent.mk
      ⟨1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
        (centerGenerators G a c k i), _⟩
  apply congrArg Algebra.Extension.Cotangent.mk
  apply Subtype.ext
  exact residueLocalizationEquiv_apply G a c k hk u (centerGenerators G a c k i)

/-- Literal Kähler differentiation of each transported generator class. -/
theorem tensorConormalGenerators_d (hk : Function.Surjective (algebraMap A k))
    (u : Ambient G a c) (i : Fin (centerGeneratorCount G a c k)) :
    letI : Algebra (tensorCenterExtension G a c k hk u).Ring (CoordinateCenter G a c k u) :=
      (tensorCenterExtension G a c k hk u).algebra₂
    letI : Module (tensorCenterExtension G a c k hk u).Ring (CoordinateCenter G a c k u) := Algebra.toModule
    (tensorCenterExtension G a c k hk u).cotangentComplex (tensorConormalGenerators G a c k hk u i) =
      1 ⊗ₜ[(tensorCenterExtension G a c k hk u).Ring]
        KaehlerDifferential.D k (tensorCenterExtension G a c k hk u).Ring
          (1 ⊗ₜ[A] algebraMap (Ambient G a c) (CoordinateAmbient G a c u)
            (centerGenerators G a c k i)) := by
  letI : Algebra (tensorCenterExtension G a c k hk u).Ring (CoordinateCenter G a c k u) :=
    (tensorCenterExtension G a c k hk u).algebra₂
  letI : Module (tensorCenterExtension G a c k hk u).Ring (CoordinateCenter G a c k u) := Algebra.toModule
  exact Algebra.Extension.cotangentComplex_mk (tensorCenterExtension G a c k hk u) _

variable [Algebra.FiniteType A B] [Fintype k]
variable (hε : IsUnit (counit (A := A) B (quotientMap G a (minorImage G a c))))

/-- Concrete basis of the canonical tensor residue extension at an identity-compatible open. -/
def TensorConormalNeighborhood (hk : Function.Surjective (algebraMap A k)) : Prop :=
  ∃ u : Ambient G a c, IsUnit (chartCounit G a c hε u) ∧
    ambientCoordinates G a c k (AlgebraicClosure k) u ∉ identityPrime G a c k hε ∧
    Algebra.Smooth k (k ⊗[A] CoordinateAmbient G a c u) ∧
    Function.Surjective (changedResiduePoint G a c k hk u) ∧
    ∃ d : ℕ, ∃ j : Fin d ↪ Fin (centerGeneratorCount G a c k),
    ∃ b : Module.Basis (Fin d) (CoordinateCenter G a c k u)
      (tensorCenterExtension G a c k hk u).Cotangent,
      ∀ i, centerGenerators G a c k (j i) ∈ integralIdeal G a c k (AlgebraicClosure k) ∧
        b i = tensorConormalGenerators G a c k hk u (j i)

theorem tensorConormalNeighborhood_exists (hk : Function.Surjective (algebraMap A k))
    (hreflect : ∀ x : A, algebraMap A k x ≠ 0 → IsUnit x) :
    TensorConormalNeighborhood G a c k hε hk := by
  obtain ⟨u, hu, hp, _, _, _, d, j, b, hb⟩ := localResidueNeighborhood_exists G a c k hε hk hreflect
  letI := tensorConormalForwardAlgebra G a c k hk u
  letI := tensorConormalBackwardAlgebra G a c k hk u
  let b' := ConormalEquivalence.basis (localResidueExtension G a c k hk u)
    (tensorCenterExtension G a c k hk u) (residueLocalizationEquiv G a c k hk u)
    ((residueCenterEquiv G a c k hk u).restrictScalars k)
    (changedResiduePoint_equiv G a c k hk u) rfl rfl b
  refine ⟨u, hu, hp, changedResidueAmbient_smooth G a c k u,
    changedResiduePoint_surjective G a c k hk u, d, j, b', ?_⟩
  intro i
  refine ⟨(hb i).1, ?_⟩
  have he := ConormalEquivalence.basis_apply (localResidueExtension G a c k hk u)
    (tensorCenterExtension G a c k hk u) (residueLocalizationEquiv G a c k hk u)
    ((residueCenterEquiv G a c k hk u).restrictScalars k)
    (changedResiduePoint_equiv G a c k hk u) rfl rfl b i
  refine he.trans ?_
  exact (congrArg (tensorConormalEquiv G a c k hk u) (hb i).2).trans
    (tensorConormalEquiv_generator G a c k hk u (j i))

end LocalDensityMass.IdentityJacobianChart.Center

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every stage derives the same identity-compatible scalar-change
chart, coordinate point and entire kernel correspondence. The selected
conormal basis now consists of integral-generator classes in this tensor extension. -/
theorem geometricDilatationStage_tensorConormalBasis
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
        Center.TensorConormalNeighborhood G a c κ hε D.reduction_surjective := by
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
  exact ⟨r, a, c, hε, Center.tensorConormalNeighborhood_exists G a c κ hε
    D.reduction_surjective hreflect⟩

end LocalDensityMass.BasedLattice
