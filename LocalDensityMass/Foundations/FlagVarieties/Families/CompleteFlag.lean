import LocalDensityMass.Foundations.FlagVarieties.Families.TriangularPoints
import LocalDensityMass.Lattice.CompleteFlagBasis
import LocalDensityMass.Foundations.FlagVarieties.Families.PrescribedFlag

/-! ANY complete flag in same Chevalley carrier has an internally
constructed adapted basis. Entire scalar subspace preservation derives both
triangular arrays and solvability of point subgroups on
every Scheme. Scheme-series and dimension/orbit claims remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance completeFlagCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance completeFlagCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance completeFlagCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance completeFlagFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance completeFlagFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance completeFlagFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance completeFlagGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0



/-- ANY complete list of subspaces constructs its basis.
No adapted basis or triangular equations are supplied to this application. -/
theorem quotientFieldCompleteFlag_basis
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥)
    (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s :=
  CompleteFlagBasis.basis_of_flag s hs hh hl

/-- In particular the prescribed flag obtains
an adapted basis without replacing its Chevalley line or carrier. -/
theorem quotientFieldBorelChevalleyFlag_basis :
    ∃ N : ℕ, ∃ c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
        L.quotientFieldBorelChevalleyFlag D m hm K := by
  apply L.quotientFieldCompleteFlag_basis D m hm K _
    (CompleteFlagBasis.chain_of_character _ _
      (L.quotientFieldBorelChevalleyFlag_chain D m hm K)) rfl
    (L.quotientFieldBorelChevalleyFlag_last D m hm K)

/-- The forward/inverse operator over entire Gamma(X).
It uses the OLD representation basis, before choosing any adapted basis. -/
def quotientFieldFlagOperator
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    Module.End (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.globalRing X ⊗[K] (L.quotientFieldBorelLineIndex D m hm K → K)) :=
  Matrix.toLin ((L.quotientFieldBorelLineBasis D m hm K).baseChange (NaiveOrthogonal.globalRing X))
    ((L.quotientFieldBorelLineBasis D m hm K).baseChange (NaiveOrthogonal.globalRing X))
    (if d then (NaiveOrthogonal.schemePointsMulEquiv 0 X
      (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).inverse
    else (NaiveOrthogonal.schemePointsMulEquiv 0 X
      (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).matrix)

/-- The same operator becomes exactly the both arrays in any basis. -/
theorem quotientFieldFlagOperator_matrix {N : ℕ}
    (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    LinearMap.toMatrix (c.baseChange (NaiveOrthogonal.globalRing X))
      (c.baseChange (NaiveOrthogonal.globalRing X)) (L.quotientFieldFlagOperator D m hm K X p d) =
      if d then (L.quotientFieldBorelTriangularArrays D m hm K c X p).inverse
      else (L.quotientFieldBorelTriangularArrays D m hm K c X p).matrix := by
  cases d
  · change LinearMap.toMatrix _ _ (Matrix.toLin _ _ _) = _
    rw [← LoweringBasis.conjugate_scalar_matrix (L.quotientFieldBorelLineBasis D m hm K) c,
      LinearMap.toMatrix_toLin,
      (L.quotientFieldBorelTriangularArrays_projections D m hm K c X p).1]
    simp
  · change LinearMap.toMatrix _ _ (Matrix.toLin _ _ _) = _
    rw [← LoweringBasis.conjugate_scalar_matrix (L.quotientFieldBorelLineBasis D m hm K) c,
      LinearMap.toMatrix_toLin,
      (L.quotientFieldBorelTriangularArrays_projections D m hm K c X p).2]
    simp

/-- Entire scalar-extended flag preservation supplies both triangular arrays. -/
theorem quotientFieldCompleteFlag_preserving_triangular
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    {N : ℕ} (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (hp : ∀ W ∈ s, ∀ (d : Bool) (z : NaiveOrthogonal.globalRing X ⊗[K]
      (L.quotientFieldBorelLineIndex D m hm K → K)),
      z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) →
      L.quotientFieldFlagOperator D m hm K X p d z ∈
        LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)) :
    TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).matrix ∧
    TriangularPoints.upper (L.quotientFieldBorelTriangularArrays D m hm K c X p).inverse := by
  constructor
  · change TriangularPoints.upper (LoweringBasis.conjugate
      (L.quotientFieldBorelLineBasis D m hm K) c (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.schemePointsMulEquiv 0 X
        (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).matrix)
    exact CompleteFlagBasis.preserves_conjugate_upper c (NaiveOrthogonal.globalRing X)
      (L.quotientFieldBorelLineBasis D m hm K) s hc _
      (fun W hW z hz => hp W hW false z hz)
  · change TriangularPoints.upper (LoweringBasis.conjugate
      (L.quotientFieldBorelLineBasis D m hm K) c (NaiveOrthogonal.globalRing X)
      (NaiveOrthogonal.schemePointsMulEquiv 0 X
        (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)).inverse)
    exact CompleteFlagBasis.preserves_conjugate_upper c (NaiveOrthogonal.globalRing X)
      (L.quotientFieldBorelLineBasis D m hm K) s hc _
      (fun W hW z hz => hp W hW true z hz)

/-- ANY complete flag yields a solvable represented image
on every scheme when its whole scalar subspaces are preserved. -/
theorem quotientFieldCompleteFlag_image_solvable
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (H : Subgroup (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)))
    (hH : ∀ p ∈ H, ∀ W ∈ s, ∀ (d : Bool) (z : NaiveOrthogonal.globalRing X ⊗[K]
      (L.quotientFieldBorelLineIndex D m hm K → K)),
      z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) →
      L.quotientFieldFlagOperator D m hm K X p d z ∈
        LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)) :
    ∃ N : ℕ, ∃ c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s) ∧
      Group.IsSolvable (H.map (L.quotientFieldBorelTriangularArrays D m hm K c X)) := by
  obtain ⟨N,c,hc⟩ := L.quotientFieldCompleteFlag_basis D m hm K s hs hh hl
  refine ⟨N,c,hc,?_⟩
  exact L.quotientFieldBorelTriangularArrays_image_solvable D m hm K c X H
    (fun p hp => L.quotientFieldCompleteFlag_preserving_triangular D m hm K s c hc X p (hH p hp))

/-- No adapted basis, triangularity, faithfulness or image-solvability premise
is supplied: ANY subgroup preserving a complete flag is solvable. -/
theorem quotientFieldCompleteFlag_subgroup_solvable
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (H : Subgroup (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)))
    (hH : ∀ p ∈ H, ∀ W ∈ s, ∀ (d : Bool) (z : NaiveOrthogonal.globalRing X ⊗[K]
      (L.quotientFieldBorelLineIndex D m hm K → K)),
      z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) →
      L.quotientFieldFlagOperator D m hm K X p d z ∈
        LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)) : Group.IsSolvable H := by
  obtain ⟨N,c,_,hc⟩ := L.quotientFieldCompleteFlag_image_solvable D m hm K s hs hh hl X H hH
  letI := hc
  letI := L.quotientFieldBorelTriangularArrays_kernel_solvable D m hm K c X
  exact SolvableRepresentationKernel.subgroup_solvable
    (L.quotientFieldBorelTriangularArrays D m hm K c X) H

end LocalDensityMass.BasedLattice
