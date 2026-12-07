import LocalDensityMass.Foundations.AffineGeometry.Coordinates.PolynomialPointDimension
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Maximal-ideal residue points control the global generic
coordinate/scheme dimension. No pure-dimension or special-fibre certificate is
assumed. Every residue point is built from its quotient map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.FlatPointDimension
universe u
variable {R S K : Type u} [CommRing R] [CommRing S] [Field K] [Algebra K S]

/-- Localizing a flat ring map at the preimage of a rational point
lifts prime chains. No common scalar algebra on the source is required. -/
theorem local_comap_krullDim_le (ε : S →ₐ[K] K) (f : R →+* S) (hflat : f.Flat) :
    ringKrullDim (Localization.AtPrime ((RationalIdentity.pointIdeal ε).comap f)) ≤
      ringKrullDim (RationalIdentity.PointRing ε) := by
  let p := (RationalIdentity.pointIdeal ε).comap f
  let g := Localization.localRingHom p (RationalIdentity.pointIdeal ε) f rfl
  have hg : g.Flat := hflat.localRingHom (RationalIdentity.pointIdeal ε) p rfl
  letI : IsLocalHom g := Localization.isLocalHom_localRingHom p _ f rfl
  exact krullDim_le_of_flat_local g hg
end LocalDensityMass.FlatPointDimension

namespace LocalDensityMass.GenericResiduePoint
open AffineEtaleReduction
universe u
variable {A K S E : Type u} [CommRing A] [Field K] [Algebra A K]
  [CommRing S] [Algebra A S] [Field E] [Algebra K E] [Algebra A E]
  [IsScalarTower A K E]

/-- Restrict the generic residue hom to the integral coordinates. -/
def coordinateMap (Q : K ⊗[A] S →ₐ[K] E) : S →ₐ[A] E :=
  (Q.restrictScalars A).comp Algebra.TensorProduct.includeRight

/-- The field point of the affine scheme. -/
def point (Q : K ⊗[A] S →ₐ[K] E) : affine (A := A) E ⟶ affine (A := A) S :=
  affineMap (coordinateMap Q)

/-- Canonical receiving-field scalar extension, with tensor order. -/
def scalarMap : K ⊗[A] S →ₐ[A] E ⊗[A] S :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom A K E) (AlgHom.id A S)

/-- Scalar extension is flat because the source coefficient ring is a field. -/
theorem scalarMap_flat : (scalarMap (A := A) (K := K) (S := S) (E := E)).toRingHom.Flat := by
  have hK : (IsScalarTower.toAlgHom A K E).toRingHom.Flat := by
    change (algebraMap K E).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact RingHom.Flat.tensorProductMap (R := A) (S := A)
    (f := IsScalarTower.toAlgHom A K E) (g := AlgHom.id A S) hK (RingHom.Flat.id S)

/-- The entire scalar-extended point evaluation is the residue map. -/
theorem evaluation_comp (Q : K ⊗[A] S →ₐ[K] E) :
    ((pointEvaluation S (point Q)).restrictScalars A).comp
      (scalarMap (A := A) (K := K) (S := S) (E := E)) = Q.restrictScalars A := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k s =>
    change pointEvaluation S (point Q) (algebraMap K E k ⊗ₜ[A] s) = Q (k ⊗ₜ[A] s)
    rw [pointEvaluation_tmul]
    change algebraMap K E k * coordinates S (affineMap (coordinateMap Q)) s = _
    rw [coordinates_affineMap]
    change algebraMap K E k * Q (1 ⊗ₜ[A] s) = Q (k ⊗ₜ[A] s)
    rw [← Q.commutes k, ← map_mul]
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply]

/-- The residue kernel is exactly the preimage of the same receiving-field point. -/
theorem kernel_comap (Q : K ⊗[A] S →ₐ[K] E) :
    RingHom.ker Q.toRingHom = (RationalIdentity.pointIdeal (pointEvaluation S (point Q))).comap
      (scalarMap (A := A) (K := K) (S := S) (E := E)).toRingHom := by
  ext z
  change Q z = 0 ↔ pointEvaluation S (point Q) (scalarMap z) = 0
  exact (congrArg (fun f : K ⊗[A] S →ₐ[A] E => f z = 0) (evaluation_comp Q)).symm.to_iff

/-- The generic residue ideal height is bounded by its geometric point
local dimension. No field-degree or closedness hypothesis is needed. -/
theorem kernel_height_le (Q : K ⊗[A] S →ₐ[K] E) :
    ((RingHom.ker Q.toRingHom).height : WithBot ENat) ≤
      ringKrullDim (RationalIdentity.PointRing (pointEvaluation S (point Q))) := by
  have h := FlatPointDimension.local_comap_krullDim_le (pointEvaluation S (point Q))
    (scalarMap (A := A) (K := K) (S := S) (E := E)).toRingHom scalarMap_flat
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    ((RationalIdentity.pointIdeal (pointEvaluation S (point Q))).comap
      (scalarMap (A := A) (K := K) (S := S) (E := E)).toRingHom)
    (Localization.AtPrime ((RationalIdentity.pointIdeal (pointEvaluation S (point Q))).comap
      (scalarMap (A := A) (K := K) (S := S) (E := E)).toRingHom))] at h
  rw [← kernel_comap Q] at h
  exact h
end LocalDensityMass.GenericResiduePoint

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable {E : Type u} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
attribute [local instance] Over.cartesianMonoidalCategory

/-- Every maximal ideal supplies its residue field and point,
so all heights of the generic coordinate algebra are bounded by d. -/
theorem geometricDilatationSource_genericField_krullDim_le (m : ℕ) :
    ringKrullDim (E ⊗[A] (L.geometricDilatationStage D m).carrier) ≤
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  let B := (L.geometricDilatationStage D m).carrier
  let R := E ⊗[A] B
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hM
  letI : M.IsMaximal := hM
  let T := R ⧸ M
  letI : Field T := Ideal.Quotient.field M
  let Q : R →ₐ[E] T := IsScalarTower.toAlgHom E R T
  have h := GenericResiduePoint.kernel_height_le (A := A) (K := E) (S := B) Q
  have hk : RingHom.ker Q.toRingHom = M := Ideal.mk_ker
  rw [hk, L.geometricDilatationSource_genericPoint_localKrullDim D m
    (GenericResiduePoint.point Q)] at h
  exact h

/-- Same generic coordinate algebra has numerical Krull dimension d.
The lower bound uses its identity, not a supplied nonempty/dimension input. -/
theorem geometricDilatationSource_genericField_krullDim (m : ℕ) :
    ringKrullDim (E ⊗[A] (L.geometricDilatationStage D m).carrier) =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  let B := (L.geometricDilatationStage D m).carrier
  letI : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let ε := pointEvaluation B (1 : affine (A := A) E ⟶ affine (A := A) B)
  have h := L.geometricDilatationSource_genericPoint_localKrullDim D m
    (1 : affine (A := A) E ⟶ affine (A := A) B)
  have hp := Ideal.height_le_ringKrullDim_of_isPrime (I := RationalIdentity.pointIdeal ε)
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (RationalIdentity.pointIdeal ε)
    (RationalIdentity.PointRing ε), h] at hp
  exact le_antisymm (L.geometricDilatationSource_genericField_krullDim_le D (E := E) m) hp

/-- Generic affine scheme dimension, via its coordinate spectrum.
Componentwise purity and special-fibre dimension remain separate obligations. -/
theorem geometricDilatationSource_genericField_schemeDimension (m : ℕ) :
    topologicalKrullDim (Spec (.of (E ⊗[A] (L.geometricDilatationStage D m).carrier))) =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  rw [show topologicalKrullDim (Spec (.of (E ⊗[A] (L.geometricDilatationStage D m).carrier))) =
      ringKrullDim (E ⊗[A] (L.geometricDilatationStage D m).carrier) from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _]
  exact L.geometricDilatationSource_genericField_krullDim D (E := E) m

/-- Same source generic fibre in its right-tensor coordinate order. -/
theorem geometricDilatationSource_genericRight_krullDim (m : ℕ) :
    ringKrullDim ((L.geometricDilatationStage D m).carrier ⊗[A] F) =
      ((n * (n - 1) / 2 : ℕ) : WithBot ENat) :=
  (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm A
    (L.geometricDilatationStage D m).carrier F).toRingEquiv).trans
      (L.geometricDilatationSource_genericField_krullDim D (E := F) m)

/-- The generic scheme pullback has dimension d via its affine spectrum description. -/
theorem geometricDilatationSource_genericFibre_dimension (m : ℕ) :
    topologicalKrullDim (pullback
      (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))) : Scheme.{u}) =
        ((n * (n - 1) / 2 : ℕ) : WithBot ENat) := by
  let e := pullbackSpecIso A (L.geometricDilatationStage D m).carrier F
  exact (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (L.geometricDilatationSource_genericRight_krullDim D m))
end LocalDensityMass.BasedLattice
