import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ClosedGaQuotientPolynomial

/-! Whole scalar equivariance of the same additive polynomial quotient.
No radical, field-point detection or arbitrary-test quotient lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
namespace LocalDensityMass.AdditiveQuotientEquivariance
universe u
variable {k : Type u} [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- The monic quotient commutes with the whole scalar tensor. -/
def tensorQuotientIso (P : Polynomial k) :
    B ⊗[k] AdjoinRoot P ≃ₐ[B] AdjoinRoot (P.map (algebraMap k B)) := by
  let e := Algebra.TensorProduct.rid k B B
  let Q := P.map (Algebra.TensorProduct.includeRight : k →ₐ[k] B ⊗[k] k).toRingHom
  have h : Q.map e.toRingHom = P.map (algebraMap k B) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [e,Algebra.TensorProduct.includeRight_apply,Algebra.smul_def]
  exact (AdjoinRoot.tensorAlgEquiv P Q rfl).trans
    (AdjoinRoot.mapAlgEquiv e Q (P.map (algebraMap k B)) (Associated.of_eq h))

/-- The same universal root is retained by the whole scalar quotient Iso. -/
theorem tensorQuotientIso_root (P : Polynomial k) :
    tensorQuotientIso B P (1 ⊗ₜ[k] AdjoinRoot.root P) =
      AdjoinRoot.root (P.map (algebraMap k B)) := by
  simp only [tensorQuotientIso,AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv,AdjoinRoot.map_root]

/-- Vanishing on the whole scalar subgroup implies monic divisibility. -/
theorem scalar_root_dvd (P : Polynomial k) (b : B)
    (h : Polynomial.aeval ((algebraMap B (B ⊗[k] AdjoinRoot P) b) *
      (1 ⊗ₜ[k] AdjoinRoot.root P)) (P.map (algebraMap k B)) = 0) :
    P.map (algebraMap k B) ∣ (P.map (algebraMap k B)).comp (Polynomial.C b * Polynomial.X) := by
  have hh := congrArg (tensorQuotientIso B P) h
  rw [map_zero,← Polynomial.aeval_algHom_apply,map_mul,AlgEquiv.commutes,tensorQuotientIso_root] at hh
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq,Polynomial.aeval_comp]
  simpa only [map_mul,Polynomial.aeval_C,Polynomial.aeval_X] using hh


/-- Monic divisibility and the leading coefficient identify the whole polynomial,
even over scalar rings with zero divisors. -/
theorem scalar_polynomial (P : Polynomial k) (hP : P.Monic) (b : Bˣ)
    (h : Polynomial.aeval ((algebraMap B (B ⊗[k] AdjoinRoot P) b.val) *
      (1 ⊗ₜ[k] AdjoinRoot.root P)) (P.map (algebraMap k B)) = 0) :
    (P.map (algebraMap k B)).comp (Polynomial.C b.val * Polynomial.X) =
      Polynomial.C (b.val ^ P.natDegree) * P.map (algebraMap k B) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · let := hB
    exact Subsingleton.elim _ _
  let := hB
  let Q := P.map (algebraMap k B)
  have hm : Q.Monic := hP.map _
  have hd : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hx : (Polynomial.C b.val * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ b.ne_zero
  have hn : Q.leadingCoeff * (Polynomial.C b.val * Polynomial.X).leadingCoeff ^ Q.natDegree ≠ 0 := by
    rw [hm.leadingCoeff,Polynomial.leadingCoeff_C_mul_X,one_mul]
    exact (b.isUnit.pow _).ne_zero
  have hdcomp := Polynomial.natDegree_comp_eq_of_mul_ne_zero hn
  have hc : (Q.comp (Polynomial.C b.val * Polynomial.X)).leadingCoeff = b.val ^ P.natDegree := by
    rw [Polynomial.leadingCoeff,hdcomp,
      Polynomial.coeff_comp_degree_mul_degree (by rw [hx];decide),
      hm.leadingCoeff,one_mul,Polynomial.leadingCoeff_C_mul_X,hd]
  have he := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm
    (scalar_root_dvd B P b.val h) (by rw [hdcomp,hx,mul_one])
  rw [hc] at he
  exact he

/-- The exact polynomial identity retains every scalar receiver value. -/
theorem scalar_value (P : Polynomial k) (hP : P.Monic) (b : Bˣ)
    (h : Polynomial.aeval ((algebraMap B (B ⊗[k] AdjoinRoot P) b.val) *
      (1 ⊗ₜ[k] AdjoinRoot.root P)) (P.map (algebraMap k B)) = 0) (x : B) :
    Polynomial.aeval (b.val*x) P = b.val ^ P.natDegree * Polynomial.aeval x P := by
  have he := congrArg (Polynomial.evalRingHom x) (scalar_polynomial B P hP b h)
  simpa [Polynomial.eval_comp,Polynomial.eval_map,Polynomial.aeval_def] using he
end LocalDensityMass.AdditiveQuotientEquivariance

namespace LocalDensityMass.WholeAdditiveQuotientAction
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
local instance quotientActionGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance quotientActionScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance quotientActionGaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable {D N Q : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj D] [GrpObj N] [GrpObj Q]
  (δ : D ⟶ Unitriangular.glObject k 1) (j : N ⟶ AdditiveGroupScheme.object k)
  [Mono j] (α : D ⊗ N ⟶ N) (he : α≫j=(𝟙 D ⊗ₘ j)≫ScalarLinearGa.action δ)
  (q : AdditiveGroupScheme.object k ⟶ Q) [IsMonHom q]
  (hk : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
    x≫q=1 ↔ ∃! n : X ⟶ N,n≫j=x)

omit [GrpObj D] [GrpObj N] in
include he hk in
/-- The same whole kernel and equivariance preserve the entire quotient relation. -/
theorem relation (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D)
    (x y : X ⟶ AdditiveGroupScheme.object k) (hxy : x≫q=y≫q) :
    (lift g x≫ScalarLinearGa.action δ)≫q=(lift g y≫ScalarLinearGa.action δ)≫q := by
  have hz : (x⁻¹*y)≫q=1 := by rw [MonObj.mul_comp,GrpObj.inv_comp,hxy,inv_mul_cancel]
  obtain ⟨n,hn,_⟩ := (hk X (x⁻¹*y)).mp hz
  have hnq : ((lift g n≫α)≫j)≫q=1 :=
    (hk X ((lift g n≫α)≫j)).mpr
      ⟨lift g n≫α,rfl,fun w hw => (cancel_mono j).mp hw⟩
  have hz' := ScalarLinearGa.equivariance_tests δ j α he X g n
  rw [hz',hn] at hnq
  have ha := ScalarLinearGa.action_additive δ X g x (x⁻¹*y)
  rw [mul_inv_cancel_left] at ha
  rw [ha,MonObj.mul_comp,hnq,mul_one]

variable [IsAffine D.left] [IsAffine Q.left] [Flat q.left] [Surjective q.left]
omit [GrpObj D] [GrpObj N] in
include he hk in
/-- The product cover descends the scalar action uniquely to Ga/N. -/
theorem exists_unique : ∃! β : D ⊗ Q ⟶ Q,
    (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q := by
  let : IsAffine (D ⊗ AdditiveGroupScheme.object k).left :=
    AffineKernelCharacterDefectDescent.product_affine _ _
  let : IsAffine (D ⊗ Q).left := AffineKernelCharacterDefectDescent.product_affine _ _
  obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover (𝟙 D) q
    inferInstance inferInstance inferInstance inferInstance
  let := hf; let := hs
  apply AffineCoverMorphismDescent.exists_unique_factor (𝟙 D ⊗ₘ q)
  intro X x y hxy
  have hg : x≫fst D (AdditiveGroupScheme.object k)=y≫fst D (AdditiveGroupScheme.object k) := by
    simpa only [Category.assoc,tensorHom_fst,Category.comp_id] using
      congrArg (fun t => t≫fst D Q) hxy
  have hz : (x≫snd D (AdditiveGroupScheme.object k))≫q=
      (y≫snd D (AdditiveGroupScheme.object k))≫q := by
    simpa only [Category.assoc,tensorHom_snd] using congrArg (fun t => t≫snd D Q) hxy
  have h := relation δ j α he q hk X (x≫fst _ _) (x≫snd _ _) (y≫snd _ _) hz
  rw [hg] at h
  rw [lift_comp_fst_snd] at h
  simpa only [lift_comp_fst_snd,Category.assoc] using
    (congrArg (fun g => (lift g (x≫snd _ _)≫ScalarLinearGa.action δ)≫q) hg).trans h
omit [GrpObj N] [Mono j] [GrpObj D] [GrpObj Q] [IsMonHom q]
  [IsAffine D.left] [IsAffine Q.left] [Flat q.left] [Surjective q.left] in
/-- The quotient triangle holds on every Scheme test. -/
theorem on_tests (β : D ⊗ Q ⟶ Q)
    (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D)
    (x : X ⟶ AdditiveGroupScheme.object k) :
    lift g (x≫q)≫β=(lift g x≫ScalarLinearGa.action δ)≫q := by
  have ht : lift g (x≫q)=lift g x≫(𝟙 D ⊗ₘ q) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,lift_fst,lift_snd,tensorHom_fst,tensorHom_snd,
        Category.comp_id,lift_snd_assoc]
  rw [ht,Category.assoc,hβ,Category.assoc]

variable [IsMonHom δ]
omit [GrpObj Q] [IsMonHom q] [IsAffine D.left] in
/-- The quotient cover reflects the whole unit-action equation. -/
theorem one (β : D ⊗ Q ⟶ Q)
    (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ Q) :
    lift (1 : X ⟶ D) x≫β=x := by
  have h : lift (1 : Q ⟶ D) (𝟙 Q)≫β=𝟙 Q := by
    apply AffineCoverMorphismDescent.hom_ext q
    simp only [comp_lift_assoc,MonObj.comp_one,Category.comp_id]
    simpa only [Category.id_comp,ScalarLinearGa.action_one] using
      on_tests δ q β hβ (AdditiveGroupScheme.object k) 1 (𝟙 _)
  have he := congrArg (fun t => x≫t) h
  simpa only [comp_lift_assoc,MonObj.comp_one,Category.comp_id] using he

omit [GrpObj Q] [IsMonHom q] in
/-- One quotient cover reflects the whole product-action equation. -/
theorem mul (β : D ⊗ Q ⟶ Q)
    (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) (x : X ⟶ Q) :
    lift (g*h) x≫β=lift g (lift h x≫β)≫β := by
  let A := (D ⊗ D) ⊗ Q
  let B := (D ⊗ D) ⊗ AdditiveGroupScheme.object k
  let p : B ⟶ A := 𝟙 (D ⊗ D) ⊗ₘ q
  let g₀ : A ⟶ D := fst _ _≫fst _ _
  let h₀ : A ⟶ D := fst _ _≫snd _ _
  let x₀ : A ⟶ Q := snd _ _
  have ht : lift (g₀*h₀) x₀≫β=lift g₀ (lift h₀ x₀≫β)≫β := by
    let : IsAffine (D ⊗ D).left := AffineKernelCharacterDefectDescent.product_affine _ _
    let : IsAffine A.left := AffineKernelCharacterDefectDescent.product_affine _ _
    let : IsAffine B.left := AffineKernelCharacterDefectDescent.product_affine _ _
    obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover (𝟙 (D ⊗ D)) q
      inferInstance inferInstance inferInstance inferInstance
    let : Flat p.left := hf
    let : Surjective p.left := hs
    apply AffineCoverMorphismDescent.hom_ext p
    simp only [p,g₀,h₀,x₀,comp_lift_assoc,MonObj.comp_mul,
      tensorHom_snd,tensorHom_fst_assoc,Category.id_comp]
    rw [on_tests δ q β hβ,on_tests δ q β hβ,on_tests δ q β hβ,ScalarLinearGa.action_mul]
  have he := congrArg (fun t => lift (lift g h) x≫t) ht
  simpa only [g₀,h₀,x₀,comp_lift_assoc,MonObj.comp_mul,lift_fst_assoc,
    lift_snd_assoc,lift_fst,lift_snd,Category.comp_id] using he
omit [GrpObj D] [IsMonHom δ] in
/-- The pair quotient cover reflects additivity of every quotient action. -/
theorem additive (β : D ⊗ Q ⟶ Q)
    (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x y : X ⟶ Q) :
    lift g (x*y)≫β=(lift g x≫β)*(lift g y≫β) := by
  let A := D ⊗ (Q ⊗ Q)
  let B := D ⊗ (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k)
  let p : B ⟶ A := 𝟙 D ⊗ₘ (q ⊗ₘ q)
  let g₀ : A ⟶ D := fst _ _
  let x₀ : A ⟶ Q := snd _ _≫fst _ _
  let y₀ : A ⟶ Q := snd _ _≫snd _ _
  have ht : lift g₀ (x₀*y₀)≫β=(lift g₀ x₀≫β)*(lift g₀ y₀≫β) := by
    let : IsAffine (Q ⊗ Q).left := AffineKernelCharacterDefectDescent.product_affine _ _
    let : IsAffine (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k).left :=
      AffineKernelCharacterDefectDescent.product_affine _ _
    let : IsAffine A.left := AffineKernelCharacterDefectDescent.product_affine _ _
    let : IsAffine B.left := AffineKernelCharacterDefectDescent.product_affine _ _
    obtain ⟨hf,hs⟩ := AffineFaithfulFlatReflection.tensor_cover q q
      inferInstance inferInstance inferInstance inferInstance
    obtain ⟨hf',hs'⟩ := AffineFaithfulFlatReflection.tensor_cover (𝟙 D) (q ⊗ₘ q)
      inferInstance inferInstance hf hs
    let : Flat p.left := hf'
    let : Surjective p.left := hs'
    apply AffineCoverMorphismDescent.hom_ext p
    simp only [p,g₀,x₀,y₀,comp_lift_assoc,MonObj.comp_mul,tensorHom_fst,
      tensorHom_snd_assoc,tensorHom_snd,Category.comp_id]
    simp only [← Category.assoc (snd D (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k))
      (fst _ _) q,← Category.assoc (snd D (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k)) (snd _ _) q]
    rw [← MonObj.mul_comp (snd D (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k)≫fst _ _)
      (snd D (AdditiveGroupScheme.object k ⊗ AdditiveGroupScheme.object k)≫snd _ _) q,
      on_tests δ q β hβ,on_tests δ q β hβ,on_tests δ q β hβ,
      ScalarLinearGa.action_additive,MonObj.mul_comp]
  have he := congrArg (fun t => lift g (lift x y)≫t) ht
  simpa only [g₀,x₀,y₀,comp_lift_assoc,MonObj.comp_mul,lift_fst_assoc,
    lift_snd_assoc,lift_fst,lift_snd] using he

omit [GrpObj Q] [IsMonHom q] in
/-- Unit and product equations give both inverse-action laws on every Scheme. -/
theorem inverse (β : D ⊗ Q ⟶ Q)
    (hβ : (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x : X ⟶ Q) :
    (lift g (lift g⁻¹ x≫β)≫β=x) ∧ (lift g⁻¹ (lift g x≫β)≫β=x) := by
  constructor <;> rw [← mul δ q β hβ]
  · rw [mul_inv_cancel,one δ q β hβ]
  · rw [inv_mul_cancel,one δ q β hβ]

/-- The action is constructed on the same quotient projection, with full regular and test laws. -/
def Action (q : AdditiveGroupScheme.object k ⟶ Q) : Prop :=
  ∃ β : D ⊗ Q ⟶ Q,
    (𝟙 D ⊗ₘ q)≫β=ScalarLinearGa.action δ≫q ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D)
      (x : X ⟶ AdditiveGroupScheme.object k),
      lift g (x≫q)≫β=(lift g x≫ScalarLinearGa.action δ)≫q) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ Q),lift (1 : X ⟶ D) x≫β=x) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g h : X ⟶ D) (x : X ⟶ Q),
      lift (g*h) x≫β=lift g (lift h x≫β)≫β) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x y : X ⟶ Q),
      lift g (x*y)≫β=(lift g x≫β)*(lift g y≫β)) ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ D) (x : X ⟶ Q),
      (lift g (lift g⁻¹ x≫β)≫β=x) ∧ (lift g⁻¹ (lift g x≫β)≫β=x)) ∧
    (∀ β' : D ⊗ Q ⟶ Q,(𝟙 D ⊗ₘ q)≫β'=ScalarLinearGa.action δ≫q → β'=β)

omit [GrpObj N] in
include he hk in
/-- Genuine whole equivariance constructs the complete quotient action internally. -/
theorem action : Action δ q := by
  obtain ⟨β,hβ,hu⟩ := exists_unique δ j α he q hk
  exact ⟨β,hβ,on_tests δ q β hβ,one δ q β hβ,mul δ q β hβ,
    additive δ q β hβ,inverse δ q β hβ,hu⟩
end LocalDensityMass.WholeAdditiveQuotientAction

namespace LocalDensityMass.WholeAdditiveQuotientAction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
local instance outputGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance outputScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable {D N : Over (NaiveOrthogonal.Base (A := k))} [GrpObj D] [GrpObj N]

/-- Constructed output retains the same whole quotient witness and adds its action. -/
def Exists (δ : D ⟶ Unitriangular.glObject k 1) (j : N ⟶ AdditiveGroupScheme.object k) : Prop :=
  ∃ (Q : Over (NaiveOrthogonal.Base (A := k))) (hQ : GrpObj Q)
    (q : AdditiveGroupScheme.object k ⟶ Q),
    letI := hQ
    IsMonHom q ∧ IsAffine Q.left ∧ Flat q.left ∧ Surjective q.left ∧
    (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k),
      x≫q=1 ↔ ∃! w : X ⟶ N, w≫j=x) ∧
    IsPullback j (toUnit N) q η[Q] ∧
    (∀ (Z : Over (NaiveOrthogonal.Base (A := k))) (f : AdditiveGroupScheme.object k ⟶ Z),
      (∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ AdditiveGroupScheme.object k)
        (n : X ⟶ N), (x*(n≫j))≫f=x≫f) → ∃! z : Q ⟶ Z, q≫z=f) ∧
    Action δ q

variable [IsAffine D.left]
  (δ : D ⟶ Unitriangular.glObject k 1) [IsMonHom δ]
  (j : N ⟶ AdditiveGroupScheme.object k) [Mono j]
  (α : D ⊗ N ⟶ N) (he : α≫j=(𝟙 D ⊗ₘ j)≫ScalarLinearGa.action δ)

include he in
/-- The OLD quotient witness itself receives the unique compatible regular action. -/
theorem of_equivariant (h : WholeAdditiveQuotient.Exists j) : Exists δ j := by
  obtain ⟨Q,hQ,q,hq,hQa,hf,hs,hk,hpb,hup⟩ := h
  let := hQ;let := hq;let := hQa;let := hf;let := hs
  exact ⟨Q,hQ,q,hq,hQa,hf,hs,hk,hpb,hup,action δ j α he q hk⟩
end LocalDensityMass.WholeAdditiveQuotientAction
namespace LocalDensityMass.TriangularLeadingQuotientAction
open TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance quotientActionLeadingKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance quotientActionLeadingKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance quotientActionLeadingUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : GroupSchemeKernel.object (k := k) q ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ GroupSchemeKernel.object (k := k) q),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫GroupSchemeKernel.inclusion (k := k) q))
variable (d : ℕ)
local instance quotientActionLeadingCoefficientGroup : GrpObj (Unitriangular.Depth.object k N d) := Unitriangular.Depth.groupObject k N d
local instance quotientActionLeadingCoefficientHom : IsMonHom (Unitriangular.Depth.inclusion k N d) := Unitriangular.Depth.inclusion_isMonHom k N d
local instance quotientActionLeadingCoefficientClosed : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left := Unitriangular.Depth.inclusion_closed k N d
local instance quotientActionLeadingCoefficientMono : Mono (Unitriangular.Depth.inclusion k N d) := Over.mono_of_mono_left _
local instance quotientActionLeadingStageGroup : GrpObj (Unitriangular.Preimage.object (k := k) f d) := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance quotientActionLeadingStageHom : IsMonHom (Unitriangular.Preimage.inclusion (k := k) f d) := ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)
local instance quotientActionLeadingScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local instance quotientActionLeadingGaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k


variable (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
local notation "J" => Unitriangular.Preimage.LeadingIntersection.stage f d cs
local instance quotientActionIntersectionStageGroup : GrpObj (J).object := (J).group
local instance quotientActionIntersectionStageHom : IsMonHom (J).inclusion := (J).isMonHom
local instance quotientActionIntersectionStageClosed : IsClosedImmersion (J).inclusion.left := (J).closed
local instance quotientActionIntersectionStageMono : Mono (J).inclusion := Over.mono_of_mono_left _


local notation "s" => TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs

/-- EXACT whole selected-layer conclusion,including labels,closed Ga coordinates and the regular action. -/
def LastLayer (δ : Fin N → Fin N → (D ⟶ Unitriangular.glObject k 1)) : Prop :=
    (𝟙 (GroupSchemeKernel.object q) : GroupSchemeKernel.object q ⟶ GroupSchemeKernel.object q) ≠ 1 →
       ∃ (i : ℕ) (hi : i+1 < (Unitriangular.Preimage.LeadingGlobal.series f N).length)
      (d : ℕ) (cs : List {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)})
      (a : {ij : Fin N × Fin N // ij.2.val=ij.1.val+(d+1)}),
      Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩) ∧
      ¬Unitriangular.Preimage.LeadingGlobal.trivial (Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i,by omega⟩=Unitriangular.Preimage.LeadingGlobal.stage f d (a::cs) ∧
      Unitriangular.Preimage.LeadingGlobal.node f N ⟨i+1,hi⟩=Unitriangular.Preimage.LeadingGlobal.stage f d cs ∧
      (letI := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
       let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
       letI := Jlast.group
       let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
       IsMonHom χ ∧ Mono χ ∧ IsClosedImmersion χ.left ∧
       Function.Surjective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k) Jlast.object χ) ∧
       (∃ e : (Polynomial k ⧸ RingHom.ker (Polynomial.aeval (CharacterIntersectionIdeals.value χ) :
         Polynomial k →ₐ[k] NaiveOrthogonal.globalRing Jlast.object).toRingHom) ≃ₐ[k] NaiveOrthogonal.globalRing Jlast.object,
         ∀ p : Polynomial k, e (Ideal.Quotient.mk _ p)=Polynomial.aeval (CharacterIntersectionIdeals.value χ) p) ∧
       TriangularLeadingAction.Descends q b c ρ ht f hf d cs ∧
       ScalarLinearGa.EquivariantAction q (δ a.val.1 a.val.2) χ
         (TriangularLeadingIntersection.conjugation q b c ρ ht f hf d cs) ∧
       WholeAdditiveQuotient.Exists χ ∧
       WholeAdditiveQuotientAction.Exists (δ a.val.1 a.val.2) χ)

variable [IsAffine D.left]
/-- The same labelled last layer and OLD quotient receive the unique compatible action internally. -/
theorem of_quotient (δ : Fin N → Fin N → (D ⟶ Unitriangular.glObject k 1))
    (h : TriangularLeadingQuotient.LastLayer q b c ρ ht f hf δ) :
    LastLayer q b c ρ ht f hf δ := by
  intro hK
  obtain ⟨i,hi,d,cs,a,hA,hB,heA,heB,hcoordinate⟩ := h hK
  refine ⟨i,hi,d,cs,a,hA,hB,heA,heB,?_⟩
  let := ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
  let Jlast := Unitriangular.Preimage.LeadingIntersection.stage f d cs
  let := Jlast.group
  let χ := Jlast.inclusion ≫ Unitriangular.Preimage.Leading.map f d a.val.1 a.val.2
  obtain ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,hlinear,hquot⟩ := hcoordinate
  let : Mono χ := hmono
  obtain ⟨hδ,α,htri,h1,hm,htests,hunique,he,hadd,hi⟩ := hlinear
  let : IsMonHom (δ a.val.1 a.val.2) := hδ
  exact ⟨hχ,hmono,hclosed,hsurj,hpoly,hdesc,
    ⟨hδ,α,htri,h1,hm,htests,hunique,he,hadd,hi⟩,hquot,
    WholeAdditiveQuotientAction.of_equivariant (δ a.val.1 a.val.2) χ α he hquot⟩
end LocalDensityMass.TriangularLeadingQuotientAction
