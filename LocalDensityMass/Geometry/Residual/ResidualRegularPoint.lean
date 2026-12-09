import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricRegularPoint
import LocalDensityMass.Geometry.Residual.ResidualHyperbolicActors
import LocalDensityMass.Geometry.Residual.ResidualSeparableLocus

/-! Whole residual spectral point of same H0. Finite ordered
products assemble supported factor points without a commutative source-group
assumption. The canonical open is nonempty and square-dense. -/
noncomputable section
open Module CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.OrderedSupport

/-- An ordered product with exactly one possibly nonunit value is that value.
No commutativity is required, either in the group or receiving algebra. -/
theorem prod_single {I M : Type*} [Monoid M] (l : List I) (hl : l.Nodup)
    (f : I → M) (i : I) (hi : i ∈ l) (hother : ∀ j ∈ l, j ≠ i → f j = 1) :
    (l.map f).prod = f i := by
  classical
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨hal,hl⟩ := List.nodup_cons.mp hl
    by_cases hai : a = i
    · subst a
      have hone : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact hother j (List.mem_cons_of_mem _ hj) (fun h => hal (h ▸ hj))
      simp only [List.map_cons,List.prod_cons,hone,mul_one]
    · rw [List.map_cons,List.prod_cons,hother a (by simp) hai,one_mul]
      apply ih hl
      · exact (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      · intro j hj hji
        exact hother j (List.mem_cons_of_mem _ hj) hji

end LocalDensityMass.OrderedSupport
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance regularHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance regularFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)) := Functor.grpObjObj

/-- Each same residual space constructs an even-symmetry word
with separable whole characteristic polynomial, including zero/odd/rank-one. -/
theorem exists_residualRegularEvenWord (i : ℕ) (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
    letI := L.residualModule D i
    letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
    ∃ g : Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)),
      g ∈ Quadratic.quadraticEvenSymmetrySubgroup (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) ∧
        g.val.toLinearMap.charpoly.Separable := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  let Q := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · have hN := L.residualEvenPolar_nondegenerate D (K := K) i he
    obtain ⟨I,hI,b,ev,g,hev,_,hg,hb⟩ := Quadratic.exists_even_eigenbasis_avoiding Q hN ∅
    letI := hI
    exact ⟨g,hg,Quadratic.charpoly_separable_of_distinct_eigenbasis b ev hev g.val.toLinearMap hb⟩
  · obtain ⟨r,hQr,hr⟩ := L.exists_normalizedResidualPolarVector D (K := K) i ho
    have hr0 : r ≠ 0 := by intro h; have hz := h ▸ hQr; exact zero_ne_one (by simpa only [map_zero] using hz)
    have hker := L.residualPolarKernel_eq_line D i ho r hQr hr
    obtain ⟨I,hI,b,ev,g,hev,hg,hb⟩ := Quadratic.exists_radical_line_even_eigenbasis Q r hr0 hker
    letI := hI
    exact ⟨g,hg,Quadratic.charpoly_separable_of_distinct_eigenbasis b ev hev g.val.toLinearMap hb⟩

/-- A supported H0 point retains the separable entire characteristic polynomial and identity on every other factor. -/
theorem exists_residualSupportedRegularPoint (i : ℕ) (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    ∃ p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D,
      (letI := L.residualModule D i
       letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
       (L.residualIdentityFieldOperator D i K p).charpoly.Separable) ∧
      ∀ j, j ≠ i → L.residualIdentityFieldOperator D j K p = 1 := by
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  letI : Module.Finite K (K ⊗[κ] L.Residual D i) := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  obtain ⟨g,hg,hsep⟩ := L.exists_residualRegularEvenWord D i K
  obtain ⟨p,hp⟩ := L.exists_residualSupportedEvenIdentityLift D i K g hg
  obtain ⟨hop,hother⟩ := L.residualSupportedEvenIdentityLift_operators D i K g p hp
  exact ⟨p,hop ▸ hsep,hother⟩

/-- ONE test H0 point has separable characteristic polynomial
on EACH active residual space. Ordered support products include the
empty-support unit and require no group splitting or commutativity. -/
theorem exists_residualIdentityRegularPoint (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K] :
    ∃ p : AffineEtaleReduction.affine (A := κ) K ⟶ L.residualIdentityObject D,
      ∀ i : ↑(L.residualIndices D),
        letI := L.residualModule D i.val
        letI : Module.Finite K (K ⊗[κ] L.Residual D i.val) := Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange K)
        (L.residualIdentityFieldOperator D i.val K p).charpoly.Separable := by
  classical
  choose p hsep hother using (fun i : ↑(L.residualIndices D) => L.exists_residualSupportedRegularPoint D i.val K)
  let l : List ↑(L.residualIndices D) := Finset.univ.toList
  refine ⟨(l.map p).prod,?_⟩
  intro i
  letI := L.residualModule D i.val
  letI : Module.Finite K (K ⊗[κ] L.Residual D i.val) := Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange K)
  let ρ := L.residualIdentityFieldOperator D i.val K
  have hsingle : (l.map (fun j => ρ (p j))).prod = ρ (p i) := by
    apply OrderedSupport.prod_single l (Finset.nodup_toList _) _ i (by simp [l])
    intro j _ hji
    apply hother j i.val
    intro h
    exact hji (Subtype.ext h.symm)
  have hop : ρ ((l.map p).prod) = ρ (p i) := by
    rw [map_list_prod,List.map_map]
    exact hsingle
  change (ρ ((l.map p).prod)).charpoly.Separable
  rw [hop]
  exact hsep i

/-- The proper native/scalar group comparison supplies a spectral point, not a point bijection used as a density certificate. -/
theorem residualIdentityGeometric_exists_regular_point :
    ∃ x : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D),
      ∀ i : ↑(L.residualIndices D),
        letI := L.residualModule D i.val
        letI : Module.Finite (AlgebraicClosure κ) (AlgebraicClosure κ ⊗[κ] L.Residual D i.val) := Module.Finite.of_basis ((L.residualQuadraticBasis D i.val).baseChange (AlgebraicClosure κ))
        (L.residualIdentityFieldOperator D i.val (AlgebraicClosure κ) (L.residualIdentityGeometricPointEquiv D x)).charpoly.Separable := by
  obtain ⟨p,hp⟩ := L.exists_residualIdentityRegularPoint D (AlgebraicClosure κ)
  refine ⟨(L.residualIdentityGeometricPointEquiv D).symm p,?_⟩
  rwa [MulEquiv.apply_symm_apply]

/-- The ordinary separability open is
nonempty, unconditionally for same data. -/
theorem residualIdentityGeometric_separable_locus_nonempty :
    (L.residualIdentityGeometricSeparableLocus D).Nonempty :=
  (L.residualIdentityGeometricSeparableLocus_nonempty_iff D).mpr
    (L.residualIdentityGeometric_exists_regular_point D)

/-- Dominance of the categorical SQUARE morphism on same true H0.
No supplied spectral point, nonempty open, torus or dominance certificate. -/
theorem residualIdentityGeometric_square_dominant :
    IsDominant ((𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.residualIdentityObject D)))^2).left := by
  obtain ⟨x,hx⟩ := L.residualIdentityGeometric_exists_regular_point D
  exact L.residualIdentityGeometric_square_dominant_of_regular_point D x hx

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance regularQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance regularNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm
local instance regularFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance regularFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj

/-- Entire true geometric reduced q-kernel inclusion is the unit, on every
scheme test, with a unit-scheme iso. The whole finite possibly
nonreduced q-kernel is retained and is not asserted to be the unit. -/
theorem quotientGeometricReducedKernel_eq_one :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1 ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm)), p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map (L.quotientReducedKernelInclusion D m hm) = 1) ∧
    Nonempty ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj (L.quotientReducedKernelObject D m hm) ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))) :=
  L.quotientGeometricReducedKernel_eq_one_of_target_square D m hm
    (L.residualIdentityGeometric_square_dominant D)

end LocalDensityMass.BasedLattice
