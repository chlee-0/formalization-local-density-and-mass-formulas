import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBasis
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe
import LocalDensityMass.LocalDensity.Basic.GramMapDifferential
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderWeight

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace LocalDensity.GramMapDifferential VolumeMatrices
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalBlockDetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalBlockDetCharZero : CharZero K := charZero K
local instance finalBlockDetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalBlockDetUltra : IsUltrametricDist K := ultrametric K
local instance finalBlockDetProper : ProperSpace K := proper K
local instance finalBlockDetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalBlockDetFintype : Fintype (Residue K) := residueFintype K
local instance finalBlockDetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalBlockDetCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalBlockDetComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "T" => gramStableTangent K L
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "Idx" => Fin d ⊕ Upper
local notation "Sym" => symmetricLattice K n
local notation "gPoint" => NaiveOrthogonal.Point L.gram K

/-- The tangent block of the composition of the physical chart with
the mixed chart. -/
def choFinal_tangentJet (B : M ≃L[K] W × U) (F : W →L[K] M) : W →L[K] W :=
  (ContinuousLinearMap.fst K W U).comp (B.toContinuousLinearMap.comp F)

set_option maxHeartbeats 800000 in
/-- The relative-form evaluation is the determinant of the tangent block
times the determinant of the inverse mixed derivative. -/
theorem choFinal_block_det (order : Idx ≃ Fin n × Fin n)
    (B : M ≃L[K] W × U) (F : W →L[K] M)
    (cols : Idx → M) (normal : Upper → U)
    (hTan : ∀ j, cols (Sum.inl j) = F (Pi.single j 1))
    (hZero : ∀ j, (B (cols (Sum.inl j))).2 = 0)
    (hNor : ∀ j, (B (cols (Sum.inr j))).2 = normal j)
    (a : K)
    (ha : a = ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det
      (fun p => B.symm (Sum.elim (fun j => (Pi.single j 1, 0))
        (fun j => (0, Pi.single j 1)) p))) :
    ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det cols =
      a * (LinearMap.det (choFinal_tangentJet K B F).toLinearMap *
        (Pi.basisFun K Upper).det normal) := by
  classical
  let b := (Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm
  let c := (Pi.basisFun K (Fin d)).prod (Pi.basisFun K Upper)
  let e := choFinal_tangentJet K B F
  let N := (Pi.basisFun K Upper).toMatrix normal
  let Q : Matrix (Fin d) Upper K := fun i j => (B (cols (Sum.inr j))).1 i
  let c' := c.map B.symm.toLinearEquiv
  have ha' : a = b.det c' := by
    rw [ha]
    congr 1
    funext p
    cases p <;> simp [c', c, Module.Basis.prod_apply, Pi.basisFun_apply]
  have hdet : b.det cols = b.det c' * c'.det cols := by
    exact congrArg (fun f : M [⋀^Idx]→ₗ[K] K => f cols) (b.det.eq_smul_basis_det c')
  rw [hdet, ← ha', Module.Basis.det_map, Module.Basis.det_apply]
  have hmat : c.toMatrix (B ∘ cols) = Matrix.fromBlocks
      (LinearMap.toMatrix' e.toLinearMap) Q 0 N := by
    ext i j
    cases i <;> cases j
    all_goals rename_i i j
    · change (c.repr (B (cols (Sum.inl j)))) (Sum.inl i) = _
      rw [Module.Basis.prod_repr_inl, Pi.basisFun_repr, hTan]
      simp [e, choFinal_tangentJet, LinearMap.toMatrix'_apply, Matrix.fromBlocks]
    · change (c.repr (B (cols (Sum.inr j)))) (Sum.inl i) = _
      simp [c, Q, Module.Basis.prod_repr_inl, Pi.basisFun_repr, Matrix.fromBlocks]
    · change (c.repr (B (cols (Sum.inl j)))) (Sum.inr i) = _
      simp [c, hZero, Module.Basis.prod_repr_inr, Pi.basisFun_repr, Matrix.fromBlocks]
    · change (c.repr (B (cols (Sum.inr j)))) (Sum.inr i) = _
      simp [c, hNor, N, Module.Basis.prod_repr_inr, Pi.basisFun_repr,
        Module.Basis.toMatrix_apply, Matrix.fromBlocks]
  change a * (c.toMatrix (B ∘ cols)).det = _
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix', ← Module.Basis.det_apply]


end LocalDensityMass.Manuscript.Section08
