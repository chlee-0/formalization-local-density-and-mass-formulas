import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidence
import LocalDensityMass.Foundations.FlatDescent.AffineTildePullback

/-! Module-sheaf graph kernels in the same tensor carrier. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
/-- Whole morphisms to a split kernel factor uniquely in any preadditive category. -/
theorem wholeSplitKernel_lift_iff {C : Type*} [Category C] [Preadditive C]
    {P Q T M : C} (i : P ⟶ Q) (r : Q ⟶ P) (q : Q ⟶ T) (s : T ⟶ Q)
    (hi : i ≫ r = 𝟙 _) (hz : i ≫ q = 0) (hd : r ≫ i + q ≫ s = 𝟙 _) (f : M ⟶ Q) :
    (∃! g : M ⟶ P, g ≫ i = f) ↔ f ≫ q = 0 := by
  constructor
  · rintro ⟨g,rfl,_⟩
    rw [Category.assoc,hz,comp_zero]
  · intro hf
    have hg : (f ≫ r) ≫ i = f := by
      have h := congrArg (fun a => f ≫ a) hd
      rw [Preadditive.comp_add,← Category.assoc f q,hf,zero_comp,add_zero,Category.comp_id] at h
      simpa only [Category.assoc] using h
    refine ⟨f ≫ r,hg,?_⟩
    intro g h
    calc
      g = g ≫ i ≫ r := by rw [hi,Category.comp_id]
      _ = f ≫ r := by rw [← Category.assoc,h]

/-- The kernel cone, with its whole categorical universal property. -/
def wholeSplitKernel_isLimit {C : Type*} [Category C] [Preadditive C]
    {P Q T : C} (i : P ⟶ Q) (r : Q ⟶ P) (q : Q ⟶ T) (s : T ⟶ Q)
    (hi : i ≫ r = 𝟙 _) (hz : i ≫ q = 0) (hd : r ≫ i + q ≫ s = 𝟙 _) :
    IsLimit (KernelFork.ofι i hz) :=
  KernelFork.IsLimit.ofι i hz
    (fun f hf => ((wholeSplitKernel_lift_iff i r q s hi hz hd f).mpr hf).choose)
    (fun f hf => ((wholeSplitKernel_lift_iff i r q s hi hz hd f).mpr hf).choose_spec.1)
    (fun f hf g hg => ((wholeSplitKernel_lift_iff i r q s hi hz hd f).mpr hf).choose_spec.2 g hg)

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (b : Basis (I ⊕ J) k V) (R : Type u) [CommRing R] [Algebra k R]

/-- The OLD left-block projection in the same scalar tensor carrier. -/
def scalarRetraction : (R ⊗[k] V) →ₗ[R] (I → R) :=
  { toFun := fun z i => (b.baseChange R).equivFun z (Sum.inl i)
    map_add' := by intros; ext i; simp
    map_smul' := by intros; ext i; simp }

/-- The right-block section in the same scalar tensor carrier. -/
def scalarComplement : (J → R) →ₗ[R] (R ⊗[k] V) :=
  (b.baseChange R).equivFun.symm.toLinearMap.comp
    (show (J → R) →ₗ[R] (I ⊕ J → R) from
    { toFun := fun y => Sum.elim 0 y
      map_add' := by intros; ext t; cases t <;> simp
      map_smul' := by intros; ext t; cases t <;> simp })

variable (A : Matrix J I R)

theorem scalarEmbedding_retraction :
    (scalarRetraction b R).comp (scalarEmbedding b R A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change (b.baseChange R).equivFun ((b.baseChange R).equivFun.symm (embedding A x)) (Sum.inl i) = x i
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem scalarEmbedding_quotient :
    (scalarQuotient b R A).comp (scalarEmbedding b R A) = 0 := by
  apply LinearMap.ext
  intro x
  funext j
  change quotient A ((b.baseChange R).equivFun ((b.baseChange R).equivFun.symm (embedding A x))) j = 0
  rw [LinearEquiv.apply_symm_apply]
  change (∑ i, A j i * x i) - (∑ i, A j i * x i) = 0
  exact sub_self _

theorem scalarComplement_quotient :
    (scalarQuotient b R A).comp (scalarComplement b R) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext j
  change quotient A ((b.baseChange R).equivFun ((b.baseChange R).equivFun.symm (Sum.elim 0 x))) j = x j
  rw [LinearEquiv.apply_symm_apply]
  simp [quotient]

/-- The entire carrier splits as the OLD graph and the quotient section. -/
theorem scalarGraph_split :
    (scalarEmbedding b R A).comp (scalarRetraction b R) +
      (scalarComplement b R).comp (scalarQuotient b R A) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply (b.baseChange R).equivFun.injective
  change (b.baseChange R).equivFun
    ((b.baseChange R).equivFun.symm (embedding A (fun i => (b.baseChange R).equivFun z (Sum.inl i))) +
      (b.baseChange R).equivFun.symm (Sum.elim 0 (quotient A ((b.baseChange R).equivFun z)))) = _
  rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  funext t
  cases t with
  | inl i =>
    change (b.baseChange R).equivFun z (Sum.inl i) + (0 : R) = (b.baseChange R).equivFun z (Sum.inl i)
    exact add_zero _
  | inr j =>
    change (∑ i, A j i * (b.baseChange R).equivFun z (Sum.inl i)) +
      ((b.baseChange R).equivFun z (Sum.inr j) - ∑ i, A j i * (b.baseChange R).equivFun z (Sum.inl i)) = _
    rw [← add_sub_assoc,add_sub_cancel_left]
    rfl

/-- The literal free graph module sheaf; its inclusion below carries all coefficients. -/
abbrev graphSheaf : (Spec (CommRingCat.of R)).Modules := tilde (ModuleCat.of R (I → R))

/-- The same tensor carrier, as a module sheaf. -/
abbrev carrierSheaf : (Spec (CommRingCat.of R)).Modules := tilde (ModuleCat.of R (R ⊗[k] V))

/-- The literal old graph quotient module sheaf. -/
abbrev quotientSheaf : (Spec (CommRingCat.of R)).Modules := tilde (ModuleCat.of R (J → R))

def graphSheafInclusion : graphSheaf (I := I) R ⟶ carrierSheaf (k := k) (V := V) R :=
  (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (scalarEmbedding b R A))

def graphSheafRetraction : carrierSheaf (k := k) (V := V) R ⟶ graphSheaf (I := I) R :=
  (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (scalarRetraction b R))

def graphSheafProjection : carrierSheaf (k := k) (V := V) R ⟶ quotientSheaf (J := J) R :=
  (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (scalarQuotient b R A))

def graphSheafSection : quotientSheaf (J := J) R ⟶ carrierSheaf (k := k) (V := V) R :=
  (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (scalarComplement b R))

theorem graphSheaf_retraction : graphSheafInclusion b R A ≫ graphSheafRetraction b R = 𝟙 _ := by
  have h : ModuleCat.ofHom (scalarEmbedding b R A) ≫ ModuleCat.ofHom (scalarRetraction b R) =
      𝟙 (ModuleCat.of R (I → R)) := by
    apply ModuleCat.hom_ext
    exact scalarEmbedding_retraction b R A
  exact ((tilde.functor (CommRingCat.of R)).map_comp _ _).symm.trans
    ((congrArg (fun f => (tilde.functor (CommRingCat.of R)).map f) h).trans
      ((tilde.functor (CommRingCat.of R)).map_id _))

theorem graphSheaf_zero : graphSheafInclusion b R A ≫ graphSheafProjection b R A = 0 := by
  have h : ModuleCat.ofHom (scalarEmbedding b R A) ≫ ModuleCat.ofHom (scalarQuotient b R A) =
      (0 : ModuleCat.of R (I → R) ⟶ ModuleCat.of R (J → R)) := by
    apply ModuleCat.hom_ext
    exact scalarEmbedding_quotient b R A
  exact ((tilde.functor (CommRingCat.of R)).map_comp _ _).symm.trans
    ((congrArg (fun f => (tilde.functor (CommRingCat.of R)).map f) h).trans
      (tilde.map_zero))

theorem graphSheaf_section : graphSheafSection b R ≫ graphSheafProjection b R A = 𝟙 _ := by
  have h : ModuleCat.ofHom (scalarComplement b R) ≫ ModuleCat.ofHom (scalarQuotient b R A) =
      𝟙 (ModuleCat.of R (J → R)) := by
    apply ModuleCat.hom_ext
    exact scalarComplement_quotient b R A
  exact ((tilde.functor (CommRingCat.of R)).map_comp _ _).symm.trans
    ((congrArg (fun f => (tilde.functor (CommRingCat.of R)).map f) h).trans
      ((tilde.functor (CommRingCat.of R)).map_id _))

theorem graphSheaf_split : graphSheafRetraction b R ≫ graphSheafInclusion b R A +
    graphSheafProjection b R A ≫ graphSheafSection b R = 𝟙 _ := by
  have h : ModuleCat.ofHom (scalarRetraction b R) ≫ ModuleCat.ofHom (scalarEmbedding b R A) +
      ModuleCat.ofHom (scalarQuotient b R A) ≫ ModuleCat.ofHom (scalarComplement b R) =
      𝟙 (ModuleCat.of R (R ⊗[k] V)) := by
    apply ModuleCat.hom_ext
    exact scalarGraph_split b R A
  let F := tilde.functor (CommRingCat.of R)
  have h₁ := (F.map_comp (ModuleCat.ofHom (scalarRetraction b R)) (ModuleCat.ofHom (scalarEmbedding b R A))).symm
  have h₂ := (F.map_comp (ModuleCat.ofHom (scalarQuotient b R A)) (ModuleCat.ofHom (scalarComplement b R))).symm
  exact (congrArg₂ (fun f g => f + g) h₁ h₂).trans
    ((tilde.map_add _ _).symm.trans ((congrArg (fun f => F.map f) h).trans (F.map_id _)))

/-- A free frame, not a supplied local-freeness premise. -/
def graphSheafFreeIso : graphSheaf (I := I) R ≅
    SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf) (ULift.{u} I) :=
  (tilde.functor (CommRingCat.of R)).mapIso
    ((Pi.basisFun R I).reindex Equiv.ulift.symm).repr.toModuleIso ≪≫ tildeFinsupp _

/-- The quotient also has a free frame of its right-block rank. -/
def quotientSheafFreeIso : quotientSheaf (J := J) R ≅
    SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf) (ULift.{u} J) :=
  (tilde.functor (CommRingCat.of R)).mapIso
    ((Pi.basisFun R J).reindex Equiv.ulift.symm).repr.toModuleIso ≪≫ tildeFinsupp _

/-- Every module-sheaf test has a unique whole graph factor iff killed by the old quotient. -/
theorem graphSheaf_lift_iff (M : (Spec (CommRingCat.of R)).Modules)
    (f : M ⟶ carrierSheaf (k := k) (V := V) R) :
    (∃! g : M ⟶ graphSheaf (I := I) R, g ≫ graphSheafInclusion b R A = f) ↔
      f ≫ graphSheafProjection b R A = 0 :=
  wholeSplitKernel_lift_iff _ _ _ _ (graphSheaf_retraction b R A)
    (graphSheaf_zero b R A) (graphSheaf_split b R A) f

/-- The same coefficient graph inclusion is the sheaf kernel. -/
def graphSheaf_kernel : IsLimit (KernelFork.ofι (graphSheafInclusion b R A) (graphSheaf_zero b R A)) :=
  wholeSplitKernel_isLimit _ _ _ _ (graphSheaf_retraction b R A)
    (graphSheaf_zero b R A) (graphSheaf_split b R A)

variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R))

/-- Sheaf pullback of the graph source, on ANY Scheme. -/
abbrev pulledGraphSheaf := (Scheme.Modules.pullback t).obj (graphSheaf (I := I) R)

abbrev pulledCarrierSheaf := (Scheme.Modules.pullback t).obj (carrierSheaf (k := k) (V := V) R)

abbrev pulledQuotientSheaf := (Scheme.Modules.pullback t).obj (quotientSheaf (J := J) R)

def pulledGraphSheafInclusion : pulledGraphSheaf (I := I) R t ⟶ pulledCarrierSheaf (k := k) (V := V) R t :=
  (Scheme.Modules.pullback t).map (graphSheafInclusion b R A)

def pulledGraphSheafRetraction : pulledCarrierSheaf (k := k) (V := V) R t ⟶ pulledGraphSheaf (I := I) R t :=
  (Scheme.Modules.pullback t).map (graphSheafRetraction b R)

def pulledGraphSheafProjection : pulledCarrierSheaf (k := k) (V := V) R t ⟶ pulledQuotientSheaf (J := J) R t :=
  (Scheme.Modules.pullback t).map (graphSheafProjection b R A)

def pulledGraphSheafSection : pulledQuotientSheaf (J := J) R t ⟶ pulledCarrierSheaf (k := k) (V := V) R t :=
  (Scheme.Modules.pullback t).map (graphSheafSection b R)

/-- Pullback preserves the whole splitting, with no flatness hypothesis. -/
theorem pulledGraphSheaf_retraction :
    pulledGraphSheafInclusion b R A t ≫ pulledGraphSheafRetraction b R t = 𝟙 _ := by
  exact ((Scheme.Modules.pullback t).map_comp _ _).symm.trans
    ((congrArg (fun f => (Scheme.Modules.pullback t).map f) (graphSheaf_retraction b R A)).trans
      ((Scheme.Modules.pullback t).map_id _))

theorem pulledGraphSheaf_zero :
    pulledGraphSheafInclusion b R A t ≫ pulledGraphSheafProjection b R A t = 0 := by
  exact ((Scheme.Modules.pullback t).map_comp _ _).symm.trans
    ((congrArg (fun f => (Scheme.Modules.pullback t).map f) (graphSheaf_zero b R A)).trans
      ((Scheme.Modules.pullback t).map_zero _ _))

theorem pulledGraphSheaf_section :
    pulledGraphSheafSection b R t ≫ pulledGraphSheafProjection b R A t = 𝟙 _ := by
  exact ((Scheme.Modules.pullback t).map_comp _ _).symm.trans
    ((congrArg (fun f => (Scheme.Modules.pullback t).map f) (graphSheaf_section b R A)).trans
      ((Scheme.Modules.pullback t).map_id _))

theorem pulledGraphSheaf_split :
    pulledGraphSheafRetraction b R t ≫ pulledGraphSheafInclusion b R A t +
      pulledGraphSheafProjection b R A t ≫ pulledGraphSheafSection b R t = 𝟙 _ := by
  let F := Scheme.Modules.pullback t
  have h₁ := (F.map_comp (graphSheafRetraction b R) (graphSheafInclusion b R A)).symm
  have h₂ := (F.map_comp (graphSheafProjection b R A) (graphSheafSection b R)).symm
  exact (congrArg₂ (fun f g => f + g) h₁ h₂).trans
    ((F.map_add).symm.trans
      ((congrArg (fun f => F.map f) (graphSheaf_split b R A)).trans (F.map_id _)))

/-- Every module-sheaf test on every Scheme: unique whole pulled graph factor iff killed. -/
theorem pulledGraphSheaf_lift_iff (M : X.Modules)
    (f : M ⟶ pulledCarrierSheaf (k := k) (V := V) R t) :
    (∃! g : M ⟶ pulledGraphSheaf (I := I) R t, g ≫ pulledGraphSheafInclusion b R A t = f) ↔
      f ≫ pulledGraphSheafProjection b R A t = 0 :=
  wholeSplitKernel_lift_iff _ _ _ _ (pulledGraphSheaf_retraction b R A t)
    (pulledGraphSheaf_zero b R A t) (pulledGraphSheaf_split b R A t) f

/-- Pullback retains the whole kernel because this sequence is explicitly split. -/
def pulledGraphSheaf_kernel :
    IsLimit (KernelFork.ofι (pulledGraphSheafInclusion b R A t) (pulledGraphSheaf_zero b R A t)) :=
  wholeSplitKernel_isLimit _ _ _ _ (pulledGraphSheaf_retraction b R A t)
    (pulledGraphSheaf_zero b R A t) (pulledGraphSheaf_split b R A t)

/-- The pulled whole graph inclusion is a Mono, from its proved retraction. -/
theorem pulledGraphSheafInclusion_mono : Mono (pulledGraphSheafInclusion b R A t) := by
  letI : IsSplitMono (pulledGraphSheafInclusion b R A t) :=
    ⟨⟨⟨pulledGraphSheafRetraction b R t,pulledGraphSheaf_retraction b R A t⟩⟩⟩
  infer_instance

variable {I' J' : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
  (c : Basis (I' ⊕ J') k V) (B : Matrix J' I' R)

/-- The same whole scalar incidence is the exact old quotient-after-embedding zero equation. -/
theorem scalarGraph_incidence_zero :
    (scalarQuotient c R B).comp (scalarEmbedding b R A) = 0 ↔
      scalarGraph b R A ≤ scalarGraph c R B := by
  rw [← scalarEmbedding_range b R A,← scalarQuotient_ker c R B]
  constructor
  · intro h z hz
    obtain ⟨x,rfl⟩ := hz
    exact congrArg (fun f => f x) h
  · intro h
    apply LinearMap.ext
    intro x
    exact h ⟨x,rfl⟩

/-- Affine sheaf incidence reflects as well as preserves the entire scalar inclusion. -/
theorem graphSheaf_incidence_zero_iff :
    graphSheafInclusion b R A ≫ graphSheafProjection c R B = 0 ↔
      scalarGraph b R A ≤ scalarGraph c R B := by
  let F := tilde.functor (CommRingCat.of R)
  letI : F.Faithful := (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).faithful
  let i := ModuleCat.ofHom (scalarEmbedding b R A)
  let q := ModuleCat.ofHom (scalarQuotient c R B)
  have he : F.map (i ≫ q) = graphSheafInclusion b R A ≫ graphSheafProjection c R B := F.map_comp _ _
  have hzero : F.map (0 : ModuleCat.of R (I → R) ⟶ ModuleCat.of R (J' → R)) = 0 := tilde.map_zero
  constructor
  · intro h
    have hh : F.map (i ≫ q) = F.map (0 : ModuleCat.of R (I → R) ⟶ ModuleCat.of R (J' → R)) :=
      he.trans (h.trans hzero.symm)
    have hz := F.map_injective hh
    exact (scalarGraph_incidence_zero b R A c B).mp (congrArg (fun f => f.hom) hz)
  · intro h
    have hz : i ≫ q = (0 : ModuleCat.of R (I → R) ⟶ ModuleCat.of R (J' → R)) := by
      apply ModuleCat.hom_ext
      exact (scalarGraph_incidence_zero b R A c B).mpr h
    exact he.symm.trans ((congrArg (fun f => F.map f) hz).trans hzero)

/-- Entire scalar inclusion iff a UNIQUE whole affine graph-sheaf receiving map. -/
theorem graphSheaf_incidence_lift_iff :
    (∃! g : graphSheaf (I := I) R ⟶ graphSheaf (I := I') R,
      g ≫ graphSheafInclusion c R B = graphSheafInclusion b R A) ↔
      scalarGraph b R A ≤ scalarGraph c R B :=
  (graphSheaf_lift_iff c R B _ _).trans (graphSheaf_incidence_zero_iff b R A c B)

/-- Whole scalar incidence gives a UNIQUE receiving map after every Scheme pullback. -/
theorem pulledGraphSheaf_incidence_lift (h : scalarGraph b R A ≤ scalarGraph c R B) :
    ∃! g : pulledGraphSheaf (I := I) R t ⟶ pulledGraphSheaf (I := I') R t,
      g ≫ pulledGraphSheafInclusion c R B t = pulledGraphSheafInclusion b R A t := by
  have hz := (graphSheaf_incidence_zero_iff b R A c B).mpr h
  apply (pulledGraphSheaf_lift_iff c R B t _ _).mpr
  exact ((Scheme.Modules.pullback t).map_comp _ _).symm.trans
    ((congrArg (fun f => (Scheme.Modules.pullback t).map f) hz).trans
      ((Scheme.Modules.pullback t).map_zero _ _))

/-- Equal entire old scalar families give a sheaf Iso fixing the same carrier. -/
def pulledGraphSheafIsoOfEq (h : scalarGraph b R A = scalarGraph c R B) :
    pulledGraphSheaf (I := I) R t ≅ pulledGraphSheaf (I := I') R t := by
  letI := pulledGraphSheafInclusion_mono b R A t
  letI := pulledGraphSheafInclusion_mono c R B t
  exact incidenceIsoOfProjections
    (pulledGraphSheaf_incidence_lift b R A t c B h.le).choose
    (pulledGraphSheaf_incidence_lift c R B t b A h.ge).choose
    (pulledGraphSheafInclusion b R A t) (pulledGraphSheafInclusion c R B t)
    (pulledGraphSheaf_incidence_lift b R A t c B h.le).choose_spec.1
    (pulledGraphSheaf_incidence_lift c R B t b A h.ge).choose_spec.1

theorem pulledGraphSheafIsoOfEq_hom_inclusion (h : scalarGraph b R A = scalarGraph c R B) :
    (pulledGraphSheafIsoOfEq b R A t c B h).hom ≫ pulledGraphSheafInclusion c R B t =
      pulledGraphSheafInclusion b R A t :=
  (pulledGraphSheaf_incidence_lift b R A t c B h.le).choose_spec.1

theorem pulledGraphSheafIsoOfEq_inv_inclusion (h : scalarGraph b R A = scalarGraph c R B) :
    (pulledGraphSheafIsoOfEq b R A t c B h).inv ≫ pulledGraphSheafInclusion b R A t =
      pulledGraphSheafInclusion c R B t :=
  (pulledGraphSheaf_incidence_lift c R B t b A h.ge).choose_spec.1

/-- Reflexive comparison is the identity on the whole pulled graph sheaf. -/
theorem pulledGraphSheafIsoOfEq_refl : (pulledGraphSheafIsoOfEq b R A t b A rfl).hom = 𝟙 _ := by
  letI := pulledGraphSheafInclusion_mono b R A t
  apply (cancel_mono (pulledGraphSheafInclusion b R A t)).mp
  rw [pulledGraphSheafIsoOfEq_hom_inclusion,Category.id_comp]

/-- Whole comparison maps satisfy the triple cocycle in the same carrier. -/
theorem pulledGraphSheafIsoOfEq_cocycle
    {I'' J'' : Type} [Fintype I''] [Fintype J''] [DecidableEq I''] [DecidableEq J'']
    (d : Basis (I'' ⊕ J'') k V) (C : Matrix J'' I'' R)
    (h : scalarGraph b R A = scalarGraph c R B) (h' : scalarGraph c R B = scalarGraph d R C) :
    (pulledGraphSheafIsoOfEq b R A t c B h).hom ≫ (pulledGraphSheafIsoOfEq c R B t d C h').hom =
      (pulledGraphSheafIsoOfEq b R A t d C (h.trans h')).hom := by
  letI := pulledGraphSheafInclusion_mono d R C t
  exact incidenceCompositionOfProjections _ _ _
    (pulledGraphSheafInclusion b R A t) (pulledGraphSheafInclusion c R B t) (pulledGraphSheafInclusion d R C t)
    (pulledGraphSheafIsoOfEq_hom_inclusion b R A t c B h)
    (pulledGraphSheafIsoOfEq_hom_inclusion c R B t d C h')
    (pulledGraphSheafIsoOfEq_hom_inclusion b R A t d C (h.trans h'))

end LocalDensityMass.SubspaceGraphChart
