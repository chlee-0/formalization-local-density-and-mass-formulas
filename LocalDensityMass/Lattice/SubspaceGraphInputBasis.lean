import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphPivotCover
import LocalDensityMass.Foundations.FlatDescent.GraphChartMorphismDescent

/-! Mixed-input basis coefficients and source-cover equality. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u v
namespace LocalDensityMass.SubspaceGraphChart
variable {k : Type u} [Field k] {I J : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {V : Type u} [AddCommGroup V] [Module k V]

/-- Changing the input basis composes the same operator with the constant basis array. -/
theorem toMatrix_input_basis (b c : Basis (I ⊕ J) k V)
    (T : Type u) [CommRing T] [Algebra k T] (f : Module.End T (T ⊗[k] V)) :
    LinearMap.toMatrix (c.baseChange T) (b.baseChange T) f =
      LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f *
        (basisMatrix c b).map (algebraMap k T) := by
  rw [basisMatrix,basisChange_matrix c b T,← LinearMap.toMatrix_comp,LinearMap.comp_id]

/-- An inverse remains an inverse after changing only the input basis. -/
theorem input_basis_inverse (b c : Basis (I ⊕ J) k V)
    (T : Type u) [CommRing T] [Algebra k T]
    (M N : Matrix (I ⊕ J) (I ⊕ J) T) (hNM : N * M = 1) :
    ((basisMatrix b c).map (algebraMap k T) * N) *
      (M * (basisMatrix c b).map (algebraMap k T)) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc N M,hNM,Matrix.one_mul]
  exact constant_inverse _ _ (basisMatrix_inverse c b) T

/-- Constant basis coefficients evaluate through every scalar algebra map. -/
theorem basisMatrix_evaluation {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (a : R →ₐ[k] S) (b c : Basis (I ⊕ J) k V) :
    ((basisMatrix b c).map (algebraMap k R)).map a =
      (basisMatrix b c).map (algebraMap k S) := by
  ext i j
  exact a.commutes _

theorem toMatrix_output_permutation (b c : Basis (I ⊕ J) k V) (σ : Equiv.Perm (I ⊕ J))
    (T : Type u) [CommRing T] [Algebra k T] (f : Module.End T (T ⊗[k] V)) :
    LinearMap.toMatrix (c.baseChange T) ((permutationBasis b σ).baseChange T) f =
      permutedMatrix σ (LinearMap.toMatrix (c.baseChange T) (b.baseChange T) f) := by
  have he : (permutationBasis b σ).baseChange T = (b.baseChange T).reindex σ.symm := by
    ext i
    simp only [permutationBasis,Basis.baseChange_apply,Basis.reindex_apply,Equiv.symm_symm]
  rw [he]
  ext i j
  simp only [LinearMap.toMatrix_apply,Basis.repr_reindex_apply,Equiv.symm_symm,
    permutedMatrix,Matrix.submatrix_apply,id_eq]


/-- Entire mixed-input image with literal receiving row permutation, abstracting basis normalization. -/
theorem scalar_transform_input_permutation (b c : Basis (I ⊕ J) k V)
    (σ : Equiv.Perm (I ⊕ J)) (T : Type u) [CommRing T] [Algebra k T]
    (f : Module.End T (T ⊗[k] V)) (A : Matrix J I T)
    (h : IsUnit (pivot (permutedMatrix σ
      (LinearMap.toMatrix (c.baseChange T) (b.baseChange T) f)) A).det) :
    (scalarGraph c T A).map f = scalarGraph (permutationBasis b σ) T
      (transform (permutedMatrix σ
        (LinearMap.toMatrix (c.baseChange T) (b.baseChange T) f)) A) := by
  rw [← toMatrix_output_permutation] at h ⊢
  exact scalar_transform_graph_between c (permutationBasis b σ) T f A h

/-- The glued-chart arrow is an open immersion over the same field. -/
theorem basisGluedChartOver_open {k : Type u} [Field k] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (I ⊕ J) k V) :
    IsOpenImmersion (LocalDensityMass.SubspaceGraphChart.basisGluedChartOver b).left :=
  LocalDensityMass.SubspaceGraphChart.basisGluedChart_open b

end LocalDensityMass.SubspaceGraphChart
namespace LocalDensityMass.GraphChartMorphismDescent
variable {B : Scheme.{u}} {I : Type v} {P Q : Over B}
  (U : I → Over B) (j : ∀ i, U i ⟶ P) [∀ i, IsOpenImmersion (j i).left]
  (cover : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)

include cover

/-- Whole regular maps agree if they agree on every old open. -/
theorem hom_ext (f g : P ⟶ Q) (h : ∀ i, j i ≫ f = j i ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply (OpenAtlasCartesian.chartCover (fun i => (U i).left) (fun i => (j i).left) cover).hom_ext
  intro i
  exact congrArg (fun z => z.left) (h i)

/-- A whole Scheme test may be compared on its entire pullback cover. -/
theorem test_hom_ext (X : Over B) (x : X ⟶ P) (f g : X ⟶ Q)
    (h : ∀ i, testInclusion U j cover X x i ≫ f = testInclusion U j cover X x i ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply (testCover U j cover X x).hom_ext
  intro i
  exact congrArg (fun z => z.left) (h i)

/-- Every pullback-cover inclusion remains open. -/
theorem testInclusion_open (X : Over B) (x : X ⟶ P) (i : I) :
    IsOpenImmersion (testInclusion U j cover X x i).left := by
  change IsOpenImmersion ((testCover U j cover X x).f i)
  exact (testCover U j cover X x).map_prop i

/-- Joint surjectivity of the entire pulled-back cover. -/
theorem testInclusion_cover (X : Over B) (x : X ⟶ P) (t : X.left) :
    ∃ i, ∃ y : (testPiece U j cover X x i).left, (testInclusion U j cover X x i).left y = t :=
  (testCover U j cover X x).exists_eq t

omit cover [∀ i, IsOpenImmersion (j i).left]

/-- Whole regular comparison of two atlases from the regular relation of their parameters. -/
theorem maps_eq_of_covers {B : Scheme.{u}} {I J : Type v} {P P' Q R : Over B}
    (U : I → Over B) (j : ∀ i, U i ⟶ P) [∀ i, IsOpenImmersion (j i).left]
    (cover : ∀ x : P.left, ∃ i, ∃ y : (U i).left, (j i).left y = x)
    (V : J → Over B) (k : ∀ t, V t ⟶ P') [∀ t, IsOpenImmersion (k t).left]
    (cover' : ∀ x : P'.left, ∃ t, ∃ y : (V t).left, (k t).left y = x)
    (F : P ⟶ Q) (G : P' ⟶ Q) (a : P ⟶ R) (b : P' ⟶ R)
    (hl : ∀ (T : Over B) (i : I) (t : J) (p : T ⟶ U i) (q : T ⟶ V t),
      p ≫ j i ≫ a = q ≫ k t ≫ b → p ≫ j i ≫ F = q ≫ k t ≫ G)
    (X : Over B) (x : X ⟶ P) (y : X ⟶ P') (h : x ≫ a = y ≫ b) :
    x ≫ F = y ≫ G := by
  apply test_hom_ext U j cover X x
  intro i
  let Y := testPiece U j cover X x i
  let ei := testInclusion U j cover X x i
  let pi := testToOpen U j cover X x i
  have hi : pi ≫ j i = ei ≫ x := testToOpen_fac U j cover X x i
  apply test_hom_ext V k cover' Y (ei ≫ y)
  intro t
  let Z := testPiece V k cover' Y (ei ≫ y) t
  let et := testInclusion V k cover' Y (ei ≫ y) t
  let pt := testToOpen V k cover' Y (ei ≫ y) t
  have ht : pt ≫ k t = et ≫ ei ≫ y := testToOpen_fac V k cover' Y (ei ≫ y) t
  have hi' : (et ≫ pi) ≫ j i = et ≫ ei ≫ x := by simp only [Category.assoc,hi]
  have hh : (et ≫ pi) ≫ j i ≫ a = pt ≫ k t ≫ b := by
    rw [← Category.assoc _ (j i) a,hi',← Category.assoc _ (k t) b,ht]
    simpa only [Category.assoc] using congrArg (fun z => et ≫ ei ≫ z) h
  have he := hl Z i t (et ≫ pi) pt hh
  rw [← Category.assoc _ (j i) F,hi',← Category.assoc _ (k t) G,ht] at he
  simpa only [Category.assoc] using he

end LocalDensityMass.GraphChartMorphismDescent
