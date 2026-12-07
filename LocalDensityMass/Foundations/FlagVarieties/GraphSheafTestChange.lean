import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphSheaf
import LocalDensityMass.Foundations.Representations.TensorActionScalarChangeBasic

/-! Change of Scheme test through the coefficient-ring scalar extension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped TensorProduct ChangeOfRings
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A commuting Scheme square compares pulled tilde sheaves with scalar extension.
The right hand side retains the literal `ModuleCat.extendScalars` object. -/
def tildeTestChangeConstruction {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R ⟶ S) (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) :
    tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f) ≅
      ModuleCat.extendScalars a.hom ⋙ (tilde.functor S ⋙ Scheme.Modules.pullback s) :=
  Functor.isoWhiskerLeft (tilde.functor R) (Scheme.Modules.pullbackComp f t) ≪≫
    Functor.isoWhiskerLeft (tilde.functor R) (Scheme.Modules.pullbackCongr h) ≪≫
    Functor.isoWhiskerLeft (tilde.functor R) (Scheme.Modules.pullbackComp s (Spec.map a)).symm ≪≫
    (Functor.associator (tilde.functor R) (Scheme.Modules.pullback (Spec.map a))
      (Scheme.Modules.pullback s)).symm ≪≫
    Functor.isoWhiskerRight (LocalDensityMass.affineTildePullbackIso a) (Scheme.Modules.pullback s) ≪≫
    Functor.associator (ModuleCat.extendScalars a.hom) (tilde.functor S) (Scheme.Modules.pullback s)

/-- The fully constructed comparison is a witness, with its exact equality. -/
theorem tildeTestChangeIso_exists {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R ⟶ S) (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) :
    ∃ e : tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f) ≅
      ModuleCat.extendScalars a.hom ⋙ (tilde.functor S ⋙ Scheme.Modules.pullback s),
      e = tildeTestChangeConstruction a f t s h :=
  ⟨tildeTestChangeConstruction a f t s h, rfl⟩

/-- Equality-selected form of the same comparison. The proved equality below
keeps the large pullback construction from unfolding during kernel comparisons. -/
def tildeTestChangeIso {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R ⟶ S) (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) :
    tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f) ≅
      ModuleCat.extendScalars a.hom ⋙ (tilde.functor S ⋙ Scheme.Modules.pullback s) :=
  Classical.choose (tildeTestChangeIso_exists a f t s h)

/-- This is EXACTLY the explicit isomorphism, including its two maps. -/
theorem tildeTestChangeIso_eq_construction {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R ⟶ S) (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) :
    tildeTestChangeIso a f t s h = tildeTestChangeConstruction a f t s h :=
  Classical.choose_spec (tildeTestChangeIso_exists a f t s h)

/-- The comparison commutes with every coefficient-module map. -/
theorem tildeTestChangeIso_naturality {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R ⟶ S) (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) {M N : ModuleCat R} (g : M ⟶ N) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback t).map ((tilde.functor R).map g)) ≫
        ((tildeTestChangeIso a f t s h).app N).hom =
      ((tildeTestChangeIso a f t s h).app M).hom ≫
        (Scheme.Modules.pullback s).map ((tilde.functor S).map
          ((ModuleCat.extendScalars a.hom).map g)) :=
  (tildeTestChangeIso a f t s h).hom.naturality g

/-- Canonical affinization supplies the square on every Scheme test, without an added premise. -/
def canonicalTildeTestChangeIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    tilde.functor Γ(X, ⊤) ⋙
        (Scheme.Modules.pullback X.toSpecΓ ⋙ Scheme.Modules.pullback f) ≅
      ModuleCat.extendScalars f.appTop.hom ⋙
        (tilde.functor Γ(Y, ⊤) ⋙ Scheme.Modules.pullback Y.toSpecΓ) :=
  tildeTestChangeIso f.appTop f X.toSpecΓ Y.toSpecΓ (Scheme.toSpecΓ_naturality f)

/-- Both graph arrows, and every other old coefficient map, satisfy the canonical square. -/
theorem canonicalTildeTestChangeIso_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : ModuleCat Γ(X, ⊤)} (g : M ⟶ N) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback X.toSpecΓ).map
        ((tilde.functor Γ(X, ⊤)).map g)) ≫
        ((canonicalTildeTestChangeIso f).app N).hom =
      ((canonicalTildeTestChangeIso f).app M).hom ≫
        (Scheme.Modules.pullback Y.toSpecΓ).map ((tilde.functor Γ(Y, ⊤)).map
          ((ModuleCat.extendScalars f.appTop.hom).map g)) :=
  (canonicalTildeTestChangeIso f).hom.naturality g

variable {k V R S : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def extendPiIso (a : R →ₐ[k] S) (I : Type) [Fintype I] [DecidableEq I] :
    (ModuleCat.extendScalars a.toRingHom).obj (ModuleCat.of R (I → R)) ≅ ModuleCat.of S (I → S) := by
  letI : Algebra R S := a.toRingHom.toAlgebra
  exact (TensorProduct.piScalarRight R S S I).toModuleIso

def extendCarrierIso (a : R →ₐ[k] S) :
    (ModuleCat.extendScalars a.toRingHom).obj (ModuleCat.of R (R ⊗[k] V)) ≅ ModuleCat.of S (S ⊗[k] V) := by
  letI : Algebra R S := a.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algHom a
  exact (AlgebraTensorModule.cancelBaseChange k R S S V).toModuleIso

theorem scalarChange_repr (a : R →ₐ[k] S) (b : Basis (I ⊕ J) k V)
    (z : R ⊗[k] V) (i : I ⊕ J) :
    (b.baseChange S).repr (LocalDensityMass.ScalarExtension.map a z) i = a ((b.baseChange R).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r v =>
    change (b.baseChange S).repr (a r ⊗ₜ[k] v) i = _
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul]
    simp only [Algebra.smul_def, map_mul, a.commutes]

theorem scalarEmbedding_change (a : R →ₐ[k] S) (b : Basis (I ⊕ J) k V)
    (A : Matrix J I R) (x : I → R) :
    LocalDensityMass.ScalarExtension.map a (scalarEmbedding b R A x) =
      scalarEmbedding b S (A.map a) (a ∘ x) := by
  apply (b.baseChange S).equivFun.injective
  funext t
  have hr := scalarChange_repr a b (scalarEmbedding b R A x) t
  change (b.baseChange S).equivFun _ t = a ((b.baseChange R).equivFun _ t) at hr
  rw [hr]
  change a ((b.baseChange R).equivFun ((b.baseChange R).equivFun.symm (embedding A x)) t) =
    (b.baseChange S).equivFun ((b.baseChange S).equivFun.symm (embedding (A.map a) (a ∘ x))) t
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  cases t with
  | inl i => rfl
  | inr j => simp [embedding, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem scalarQuotient_change (a : R →ₐ[k] S) (b : Basis (I ⊕ J) k V)
    (A : Matrix J I R) (z : R ⊗[k] V) :
    scalarQuotient b S (A.map a) (LocalDensityMass.ScalarExtension.map a z) =
      a ∘ scalarQuotient b R A z := by
  funext j
  change (b.baseChange S).repr (LocalDensityMass.ScalarExtension.map a z) (Sum.inr j) -
    (∑ i, a (A j i) * (b.baseChange S).repr (LocalDensityMass.ScalarExtension.map a z) (Sum.inl i)) =
      a ((b.baseChange R).repr z (Sum.inr j) - ∑ i, A j i * (b.baseChange R).repr z (Sum.inl i))
  simp only [scalarChange_repr, map_sub, map_sum, map_mul]

theorem extendPiIso_one (a : R →ₐ[k] S) (x : I → R) :
    (extendPiIso a I).hom ((1 : S) ⊗ₜ[R,a.toRingHom] x) = a ∘ x := by
  letI : Algebra R S := a.toRingHom.toAlgebra
  change TensorProduct.piScalarRight R S S I (1 ⊗ₜ[R] x) = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i
  change a (x i) * 1 = _
  exact mul_one _

theorem extendCarrierIso_one (a : R →ₐ[k] S) (z : R ⊗[k] V) :
    (extendCarrierIso (V := V) a).hom ((1 : S) ⊗ₜ[R,a.toRingHom] z) = LocalDensityMass.ScalarExtension.map a z := by
  letI : Algebra R S := a.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algHom a
  change AlgebraTensorModule.cancelBaseChange k R S S V (1 ⊗ₜ[R] z) = _
  exact LocalDensityMass.TensorActionScalarChange.cancel_one z

theorem extendEmbedding_triangle (a : R →ₐ[k] S) (b : Basis (I ⊕ J) k V) (A : Matrix J I R) :
    (ModuleCat.extendScalars a.toRingHom).map (ModuleCat.ofHom (scalarEmbedding b R A)) ≫
      (extendCarrierIso (V := V) a).hom =
    (extendPiIso a I).hom ≫ ModuleCat.ofHom (scalarEmbedding b S (A.map a)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (extendCarrierIso (V := V) a).hom
      ((ModuleCat.extendScalars a.toRingHom).map (ModuleCat.ofHom (scalarEmbedding b R A)) ((1 : S) ⊗ₜ[R,a.toRingHom] x)) =
    scalarEmbedding b S (A.map a) ((extendPiIso a I).hom ((1 : S) ⊗ₜ[R,a.toRingHom] x))
  calc
    _ = (extendCarrierIso (V := V) a).hom ((1 : S) ⊗ₜ[R,a.toRingHom] scalarEmbedding b R A x) := rfl
    _ = LocalDensityMass.ScalarExtension.map a (scalarEmbedding b R A x) := extendCarrierIso_one a _
    _ = scalarEmbedding b S (A.map a) (a ∘ x) := scalarEmbedding_change a b A x
    _ = _ := congrArg (scalarEmbedding b S (A.map a)) (extendPiIso_one a x).symm

theorem extendQuotient_triangle (a : R →ₐ[k] S) (b : Basis (I ⊕ J) k V) (A : Matrix J I R) :
    (ModuleCat.extendScalars a.toRingHom).map (ModuleCat.ofHom (scalarQuotient b R A)) ≫
      (extendPiIso a J).hom =
    (extendCarrierIso (V := V) a).hom ≫ ModuleCat.ofHom (scalarQuotient b S (A.map a)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change (extendPiIso a J).hom
      ((ModuleCat.extendScalars a.toRingHom).map (ModuleCat.ofHom (scalarQuotient b R A)) ((1 : S) ⊗ₜ[R,a.toRingHom] z)) =
    scalarQuotient b S (A.map a) ((extendCarrierIso (V := V) a).hom ((1 : S) ⊗ₜ[R,a.toRingHom] z))
  calc
    _ = (extendPiIso a J).hom ((1 : S) ⊗ₜ[R,a.toRingHom] scalarQuotient b R A z) := rfl
    _ = a ∘ scalarQuotient b R A z := extendPiIso_one a _
    _ = scalarQuotient b S (A.map a) (LocalDensityMass.ScalarExtension.map a z) := (scalarQuotient_change a b A z).symm
    _ = _ := congrArg (scalarQuotient b S (A.map a)) (extendCarrierIso_one a z).symm


/-- Refine the test-change comparison by a coefficient-module isomorphism. -/
def tildeTestChangeModuleIso {R₀ S₀ : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R₀ ⟶ S₀) (f : Y ⟶ X) (t : X ⟶ Spec R₀) (s : Y ⟶ Spec S₀)
    (h : f ≫ t = s ≫ Spec.map a) (M : ModuleCat R₀) (N : ModuleCat S₀)
    (e : (ModuleCat.extendScalars a.hom).obj M ≅ N) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback t).obj (tilde M)) ≅
      (Scheme.Modules.pullback s).obj (tilde N) :=
  (tildeTestChangeIso a f t s h).app M ≪≫
    (Scheme.Modules.pullback s).mapIso ((tilde.functor S₀).mapIso e)

/-- A coefficient-module square yields the whole sheaf comparison square. -/
theorem tildeTestChangeModuleIso_naturality {R₀ S₀ : CommRingCat.{u}} {X Y : Scheme.{u}}
    (a : R₀ ⟶ S₀) (f : Y ⟶ X) (t : X ⟶ Spec R₀) (s : Y ⟶ Spec S₀)
    (h : f ≫ t = s ≫ Spec.map a) {M M' : ModuleCat R₀} {N N' : ModuleCat S₀}
    (g : M ⟶ M') (g' : N ⟶ N')
    (e : (ModuleCat.extendScalars a.hom).obj M ≅ N)
    (e' : (ModuleCat.extendScalars a.hom).obj M' ≅ N')
    (hg : (ModuleCat.extendScalars a.hom).map g ≫ e'.hom = e.hom ≫ g') :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback t).map ((tilde.functor R₀).map g)) ≫
        (tildeTestChangeModuleIso a f t s h M' N' e').hom =
      (tildeTestChangeModuleIso a f t s h M N e).hom ≫
        (Scheme.Modules.pullback s).map ((tilde.functor S₀).map g') := by
  let G := tilde.functor S₀ ⋙ Scheme.Modules.pullback s
  let θ := tildeTestChangeIso a f t s h
  change _ ≫ θ.hom.app M' ≫ G.map e'.hom = (θ.hom.app M ≫ G.map e.hom) ≫ G.map g'
  have hn : (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback t).map ((tilde.functor R₀).map g)) ≫
      θ.hom.app M' = θ.hom.app M ≫ G.map ((ModuleCat.extendScalars a.hom).map g) :=
    tildeTestChangeIso_naturality a f t s h g
  calc
    _ = (θ.hom.app M ≫ G.map ((ModuleCat.extendScalars a.hom).map g)) ≫ G.map e'.hom := by
      rw [← Category.assoc, hn]
    _ = θ.hom.app M ≫ G.map ((ModuleCat.extendScalars a.hom).map g ≫ e'.hom) := by
      rw [G.map_comp, Category.assoc]
    _ = θ.hom.app M ≫ G.map (e.hom ≫ g') := congrArg (fun z => θ.hom.app M ≫ G.map z) hg
    _ = _ := by rw [G.map_comp, Category.assoc]

variable {X Y : Scheme.{u}} (a : R →ₐ[k] S) (f : Y ⟶ X)
  (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
  (h : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))

/-- The old graph source on the NEW test, with no extra scalar compatibility premise. -/
def graphSheafTestChangeIso :
    (Scheme.Modules.pullback f).obj (pulledGraphSheaf (I := I) R t) ≅ pulledGraphSheaf (I := I) S s :=
  tildeTestChangeModuleIso (CommRingCat.ofHom a.toRingHom) f t s h _ _ (extendPiIso a I)

/-- Cancellation gives the same carrier on the new test. No basis enters this map. -/
def carrierSheafTestChangeIso :
    (Scheme.Modules.pullback f).obj (pulledCarrierSheaf (k := k) (V := V) R t) ≅
      pulledCarrierSheaf (k := k) (V := V) S s :=
  tildeTestChangeModuleIso (CommRingCat.ofHom a.toRingHom) f t s h _ _ (extendCarrierIso a)

/-- The OLD quotient of its right-block rank on the NEW test. -/
def quotientSheafTestChangeIso :
    (Scheme.Modules.pullback f).obj (pulledQuotientSheaf (J := J) R t) ≅ pulledQuotientSheaf (J := J) S s :=
  tildeTestChangeModuleIso (CommRingCat.ofHom a.toRingHom) f t s h _ _ (extendPiIso a J)

/-- The comparison retains the whole OLD graph embedding after coefficient change. -/
theorem graphSheafTestChange_inclusion (b : Basis (I ⊕ J) k V) (A : Matrix J I R) :
    (Scheme.Modules.pullback f).map (pulledGraphSheafInclusion b R A t) ≫
        (carrierSheafTestChangeIso (V := V) a f t s h).hom =
      (graphSheafTestChangeIso (I := I) a f t s h).hom ≫ pulledGraphSheafInclusion b S (A.map a) s :=
  tildeTestChangeModuleIso_naturality (CommRingCat.ofHom a.toRingHom) f t s h
    (ModuleCat.ofHom (scalarEmbedding b R A)) (ModuleCat.ofHom (scalarEmbedding b S (A.map a)))
    (extendPiIso a I) (extendCarrierIso a) (extendEmbedding_triangle a b A)

/-- The same comparison also retains the whole OLD quotient, not only the submodule image. -/
theorem graphSheafTestChange_projection (b : Basis (I ⊕ J) k V) (A : Matrix J I R) :
    (Scheme.Modules.pullback f).map (pulledGraphSheafProjection b R A t) ≫
        (quotientSheafTestChangeIso (J := J) a f t s h).hom =
      (carrierSheafTestChangeIso (V := V) a f t s h).hom ≫ pulledGraphSheafProjection b S (A.map a) s :=
  tildeTestChangeModuleIso_naturality (CommRingCat.ofHom a.toRingHom) f t s h
    (ModuleCat.ofHom (scalarQuotient b R A)) (ModuleCat.ofHom (scalarQuotient b S (A.map a)))
    (extendCarrierIso a) (extendPiIso a J) (extendQuotient_triangle a b A)

section CanonicalGraph
variable {X₀ Y₀ : Over (NaiveOrthogonal.Base (A := k))} (f₀ : Y₀ ⟶ X₀)

def canonicalGraphSheafTestChangeIso :
    (Scheme.Modules.pullback f₀.left).obj
        (pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X₀) X₀.left.toSpecΓ) ≅
      pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing Y₀) Y₀.left.toSpecΓ :=
  graphSheafTestChangeIso (NaiveOrthogonal.globalPullback f₀)
    f₀.left X₀.left.toSpecΓ Y₀.left.toSpecΓ (Scheme.toSpecΓ_naturality f₀.left)

def canonicalCarrierSheafTestChangeIso :
    (Scheme.Modules.pullback f₀.left).obj
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing X₀) X₀.left.toSpecΓ) ≅
      pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Y₀) Y₀.left.toSpecΓ :=
  carrierSheafTestChangeIso (NaiveOrthogonal.globalPullback f₀)
    f₀.left X₀.left.toSpecΓ Y₀.left.toSpecΓ (Scheme.toSpecΓ_naturality f₀.left)

def canonicalQuotientSheafTestChangeIso :
    (Scheme.Modules.pullback f₀.left).obj
        (pulledQuotientSheaf (J := J) (NaiveOrthogonal.globalRing X₀) X₀.left.toSpecΓ) ≅
      pulledQuotientSheaf (J := J) (NaiveOrthogonal.globalRing Y₀) Y₀.left.toSpecΓ :=
  quotientSheafTestChangeIso (NaiveOrthogonal.globalPullback f₀)
    f₀.left X₀.left.toSpecΓ Y₀.left.toSpecΓ (Scheme.toSpecΓ_naturality f₀.left)

theorem canonicalGraphSheafTestChange_inclusion (b : Basis (I ⊕ J) k V)
    (q₀ : X₀ ⟶ object k I J) :
    (Scheme.Modules.pullback f₀.left).map
        (pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing X₀) (coordinates q₀) X₀.left.toSpecΓ) ≫
        (canonicalCarrierSheafTestChangeIso (V := V) f₀).hom =
      (canonicalGraphSheafTestChangeIso (I := I) f₀).hom ≫
        pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing Y₀) (coordinates (f₀ ≫ q₀)) Y₀.left.toSpecΓ := by
  have hc := congrArg (fun B => pulledGraphSheafInclusion b
    (NaiveOrthogonal.globalRing Y₀) B Y₀.left.toSpecΓ) (coordinates_precompose f₀ q₀)
  calc
    _ = (canonicalGraphSheafTestChangeIso (I := I) f₀).hom ≫
        pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing Y₀)
          ((coordinates q₀).map (NaiveOrthogonal.globalPullback f₀)) Y₀.left.toSpecΓ :=
      graphSheafTestChange_inclusion (NaiveOrthogonal.globalPullback f₀)
        f₀.left X₀.left.toSpecΓ Y₀.left.toSpecΓ (Scheme.toSpecΓ_naturality f₀.left) b (coordinates q₀)
    _ = _ := congrArg (fun z => (canonicalGraphSheafTestChangeIso (I := I) f₀).hom ≫ z) hc.symm

theorem canonicalGraphSheafTestChange_projection (b : Basis (I ⊕ J) k V)
    (q₀ : X₀ ⟶ object k I J) :
    (Scheme.Modules.pullback f₀.left).map
        (pulledGraphSheafProjection b (NaiveOrthogonal.globalRing X₀) (coordinates q₀) X₀.left.toSpecΓ) ≫
        (canonicalQuotientSheafTestChangeIso (J := J) f₀).hom =
      (canonicalCarrierSheafTestChangeIso (V := V) f₀).hom ≫
        pulledGraphSheafProjection b (NaiveOrthogonal.globalRing Y₀) (coordinates (f₀ ≫ q₀)) Y₀.left.toSpecΓ := by
  have hc := congrArg (fun B => pulledGraphSheafProjection b
    (NaiveOrthogonal.globalRing Y₀) B Y₀.left.toSpecΓ) (coordinates_precompose f₀ q₀)
  calc
    _ = (canonicalCarrierSheafTestChangeIso (V := V) f₀).hom ≫
        pulledGraphSheafProjection b (NaiveOrthogonal.globalRing Y₀)
          ((coordinates q₀).map (NaiveOrthogonal.globalPullback f₀)) Y₀.left.toSpecΓ :=
      graphSheafTestChange_projection (NaiveOrthogonal.globalPullback f₀)
        f₀.left X₀.left.toSpecΓ Y₀.left.toSpecΓ (Scheme.toSpecΓ_naturality f₀.left) b (coordinates q₀)
    _ = _ := congrArg (fun z => (canonicalCarrierSheafTestChangeIso (V := V) f₀).hom ≫ z) hc.symm
end CanonicalGraph

end LocalDensityMass.SubspaceGraphChart
