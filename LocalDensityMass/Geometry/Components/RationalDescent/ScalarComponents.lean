import LocalDensityMass.Geometry.Components.RationalDescent.ScalarFiberComponents
import LocalDensityMass.Geometry.Components.ComponentSchemes.TerminalComponentEquiv

/-! Residue-field automorphisms on the same geometric source fibre.
The component permutations and reflected-value laws are derived from scalar maps/projections. Multiplicativity/Frobenius/quotient scheme are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Field Spec automorphism, with its contravariant scalar orientation. -/
def scalarFieldIso (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    Spec (CommRingCat.of (AlgebraicClosure κ)) ≅ Spec (CommRingCat.of (AlgebraicClosure κ)) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

/-- Entire base-reduction is fixed, from κ-algebra compatibility. -/
theorem scalarFieldIso_residue (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (scalarFieldIso σ).hom ≫ geometricResidueMap (A := A) D =
      geometricResidueMap (A := A) D := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction)) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes (D.reduction a)

/-- κ-automorphism also preserves all A-scalars. -/
def scalarAlgebraEquiv (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    AlgebraicClosure κ ≃ₐ[A] AlgebraicClosure κ := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact { __ := σ.toRingEquiv, commutes' := fun a => σ.commutes (D.reduction a) }

/-- Scalar automorphism of the exact retained geometric source scheme. -/
def geometricScalarIso (m : ℕ) (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.geometricFiber D m ≅ L.geometricFiber D m :=
  ScalarFiber.iso (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (scalarFieldIso σ) (scalarFieldIso_residue D σ)

/-- Entire first projection preserves every integral coordinate. -/
theorem geometricScalarIso_fst (m : ℕ) (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m σ).hom ≫
      pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (geometricResidueMap (A := A) D) =
      pullback.fst (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (geometricResidueMap (A := A) D) := ScalarFiber.map_fst (geometricResidueMap (A := A) D)
  (affine (A := A) (L.geometricDilatationStage D m).carrier)
  (scalarFieldIso σ) (scalarFieldIso_residue D σ)

/-- Entire second projection retains the field automorphism. -/
theorem geometricScalarIso_snd (m : ℕ) (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m σ).hom ≫
      pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (geometricResidueMap (A := A) D) =
      pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
        (geometricResidueMap (A := A) D) ≫ (scalarFieldIso σ).hom :=
  ScalarFiber.map_snd (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (scalarFieldIso σ) (scalarFieldIso_residue D σ)

/-- Constructed permutation of same topological geometric classes. -/
def scalarComponentEquiv (m : ℕ) (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.geometricComponents D m ≃ L.geometricComponents D m :=
  schemeComponentEquiv (L.geometricScalarIso D m σ)

theorem scalarComponentEquiv_class (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (x : L.geometricFiber D m) :
    L.scalarComponentEquiv D m σ (L.geometricComponentClass D m x) =
      L.geometricComponentClass D m ((L.geometricScalarIso D m σ).hom x) := rfl

/-- Identity field automorphism gives the identity source-fibre map. -/
theorem geometricScalarIso_refl (m : ℕ) :
    (L.geometricScalarIso D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _)).hom = 𝟙 _ := by
  let b := geometricResidueMap (A := A) D
  let G := affine (A := A) (L.geometricDilatationStage D m).carrier
  let ps := pullback.snd G.hom b
  have he : (scalarFieldIso (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _)).hom = 𝟙 _ :=
    Spec.map_id _
  apply pullback.hom_ext
  · exact (L.geometricScalarIso_fst D m _).trans (Category.id_comp _).symm
  · exact (L.geometricScalarIso_snd D m _).trans
      ((congrArg (fun q => ps ≫ q) he).trans
        ((Category.comp_id ps).trans (Category.id_comp ps).symm))

/-- Contravariant scalar orientation retains the entire composition diagram. -/
theorem geometricScalarIso_trans (m : ℕ)
    (σ τ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m (σ.trans τ)).hom =
      (L.geometricScalarIso D m τ).hom ≫ (L.geometricScalarIso D m σ).hom := by
  let b := geometricResidueMap (A := A) D
  let G := affine (A := A) (L.geometricDilatationStage D m).carrier
  let pf := pullback.fst G.hom b
  let ps := pullback.snd G.hom b
  let tσ := (L.geometricScalarIso D m σ).hom
  let tτ := (L.geometricScalarIso D m τ).hom
  let tστ := (L.geometricScalarIso D m (σ.trans τ)).hom
  let sσ := (scalarFieldIso σ).hom
  let sτ := (scalarFieldIso τ).hom
  let sστ := (scalarFieldIso (σ.trans τ)).hom
  have hfσ : tσ ≫ pf = pf := L.geometricScalarIso_fst D m σ
  have hfτ : tτ ≫ pf = pf := L.geometricScalarIso_fst D m τ
  have hfστ : tστ ≫ pf = pf := L.geometricScalarIso_fst D m (σ.trans τ)
  have hsσ : tσ ≫ ps = ps ≫ sσ := L.geometricScalarIso_snd D m σ
  have hsτ : tτ ≫ ps = ps ≫ sτ := L.geometricScalarIso_snd D m τ
  have hsστ : tστ ≫ ps = ps ≫ sστ := L.geometricScalarIso_snd D m (σ.trans τ)
  have he : sστ = sτ ≫ sσ := by
    exact Spec.map_comp (CommRingCat.ofHom σ.toRingHom) (CommRingCat.ofHom τ.toRingHom)
  apply pullback.hom_ext
  · exact hfστ.trans ((Category.assoc tτ tσ pf).trans
      ((congrArg (fun q => tτ ≫ q) hfσ).trans hfτ)).symm
  · have hr : (tτ ≫ tσ) ≫ ps = ps ≫ (sτ ≫ sσ) := by
      exact (Category.assoc tτ tσ ps).trans
        ((congrArg (fun q => tτ ≫ q) hsσ).trans
          ((Category.assoc tτ ps sσ).symm.trans
            ((congrArg (fun q => q ≫ sσ) hsτ).trans (Category.assoc ps sτ sσ))))
    exact hsστ.trans ((congrArg (fun q => ps ≫ q) he).trans hr.symm)

/-- Identity scalar permutation is proved on every component. -/
theorem scalarComponentEquiv_refl (m : ℕ) (c : L.geometricComponents D m) :
    L.scalarComponentEquiv D m (AlgEquiv.refl : AlgebraicClosure κ ≃ₐ[κ] _) c = c := by
  refine Quotient.inductionOn c ?_
  intro x
  change ConnectedComponents.mk ((L.geometricScalarIso D m _).hom x) = ConnectedComponents.mk x
  exact congrArg ConnectedComponents.mk
    (congrArg (fun f : L.geometricFiber D m ⟶ L.geometricFiber D m => f x)
      (L.geometricScalarIso_refl D m))

/-- Scalar component permutations retain precise contravariant composition. -/
theorem scalarComponentEquiv_trans (m : ℕ)
    (σ τ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m) :
    L.scalarComponentEquiv D m (σ.trans τ) c =
      L.scalarComponentEquiv D m σ (L.scalarComponentEquiv D m τ c) := by
  refine Quotient.inductionOn c ?_
  intro x
  change ConnectedComponents.mk ((L.geometricScalarIso D m (σ.trans τ)).hom x) =
    ConnectedComponents.mk ((L.geometricScalarIso D m σ).hom
      ((L.geometricScalarIso D m τ).hom x))
  exact congrArg ConnectedComponents.mk
    (congrArg (fun f : L.geometricFiber D m ⟶ L.geometricFiber D m => f x)
      (L.geometricScalarIso_trans D m σ τ))

/-- Permutation of the constructed finite component group's underlying
set. Multiplicativity is not assumed or inferred from this equivalence. -/
def scalarComponentGroupEquiv (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.geometricComponentGroup D m ≃ L.geometricComponentGroup D m :=
  (L.componentClassesEquiv D m).trans
    ((L.scalarComponentEquiv D m σ).trans (L.componentClassesEquiv D m).symm)

/-- Same old-class diagram for every component-group element. -/
theorem scalarComponentGroupEquiv_classes (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    L.componentClassesEquiv D m (L.scalarComponentGroupEquiv D m σ c) =
      L.scalarComponentEquiv D m σ (L.componentClassesEquiv D m c) := by
  simp [scalarComponentGroupEquiv]

/-- Scalar automorphism commutes with entire retained geometric chain map. -/
theorem geometricScalarIso_chain (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    (L.geometricScalarIso D m σ).hom ≫ (L.geometricChainComparison D m).left =
      (L.geometricChainComparison D m).left ≫ (L.geometricScalarIso D 0 σ).hom :=
  ScalarFiber.map_natural (geometricResidueMap (A := A) D)
    (affine (A := A) (L.geometricDilatationStage D m).carrier)
    (L.geometricDilatationChainComparisonOver D m)
    (scalarFieldIso σ) (scalarFieldIso_residue D σ)

/-- Entire chain component map retains the topological comparison. -/
theorem componentChainMap_classes (m : ℕ) (c : L.geometricComponentGroup D m) :
    L.componentClassesEquiv D 0 (L.componentChainMap D m c) =
      schemeComponentMap (L.geometricChainComparison D m).left
        (L.componentClassesEquiv D m c) := by
  refine Quotient.inductionOn c ?_
  intro p
  change L.componentClassesEquiv D 0
    (L.componentChainMap D m (L.componentProjection D m p)) =
    schemeComponentMap (L.geometricChainComparison D m).left
      (L.componentClassesEquiv D m (L.componentProjection D m p))
  rw [componentChainMap_class, componentClassesEquiv_projection]
  rfl

/-- Scalar component permutation commutes with same chain on every class. -/
theorem scalarComponentEquiv_chain (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponents D m) :
    schemeComponentMap (L.geometricChainComparison D m).left
      (L.scalarComponentEquiv D m σ c) =
    L.scalarComponentEquiv D 0 σ
      (schemeComponentMap (L.geometricChainComparison D m).left c) :=
  schemeComponentEquiv_natural _ _ _ (L.geometricScalarIso_chain D m σ) c

/-- Same finite component-group underlying sets retain entire scalar/chain diagram. -/
theorem scalarComponentGroupEquiv_chain (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (c : L.geometricComponentGroup D m) :
    L.componentChainMap D m (L.scalarComponentGroupEquiv D m σ c) =
      L.scalarComponentGroupEquiv D 0 σ (L.componentChainMap D m c) := by
  apply (L.componentClassesEquiv D 0).injective
  let q : L.geometricComponentGroup D m → L.geometricComponentGroup D 0 := L.componentChainMap D m
  let C : L.geometricComponentGroup D m → L.geometricComponents D m := L.componentClassesEquiv D m
  let C0 : L.geometricComponentGroup D 0 → L.geometricComponents D 0 := L.componentClassesEquiv D 0
  let a : L.geometricComponents D m → L.geometricComponents D 0 :=
    schemeComponentMap (L.geometricChainComparison D m).left
  let pm : L.geometricComponentGroup D m → L.geometricComponentGroup D m := L.scalarComponentGroupEquiv D m σ
  let p0 : L.geometricComponentGroup D 0 → L.geometricComponentGroup D 0 := L.scalarComponentGroupEquiv D 0 σ
  let sm : L.geometricComponents D m → L.geometricComponents D m := L.scalarComponentEquiv D m σ
  let s0 : L.geometricComponents D 0 → L.geometricComponents D 0 := L.scalarComponentEquiv D 0 σ
  have h1 : C0 (q (pm c)) = a (C (pm c)) := L.componentChainMap_classes D m _
  have hc : C (pm c) = sm (C c) := L.scalarComponentGroupEquiv_classes D m σ c
  have h2 : a (C (pm c)) = a (sm (C c)) := congrArg a hc
  have h3 : a (sm (C c)) = s0 (a (C c)) := L.scalarComponentEquiv_chain D m σ _
  have hq : C0 (q c) = a (C c) := L.componentChainMap_classes D m c
  have h4 : s0 (a (C c)) = s0 (C0 (q c)) := congrArg s0 hq.symm
  have h5 : s0 (C0 (q c)) = C0 (p0 (q c)) :=
    (L.scalarComponentGroupEquiv_classes D 0 σ _).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

section Reflections
variable [IsAdicComplete (maximalIdeal A) A]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- ALL geometric evaluations retain their entire inverse scalar twist.
No residue algebra Smooth over A is used. -/
theorem geometricScalarIso_evaluation (m : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (S : Type u) [CommRing S] [Algebra A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (f : (L.geometricDilatationStage D m).carrier →ₐ[A] S),
    geometricAlgebraPoint D _ S ρ f ≫ (L.geometricScalarIso D m σ).hom =
      (scalarFieldIso σ).hom ≫ geometricAlgebraPoint D _ S
        ((scalarAlgebraEquiv D σ.symm).toAlgHom.comp ρ) f := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ f
  let R := (L.geometricDilatationStage D m).carrier
  let b := geometricResidueMap (A := A) D
  let G := affine (A := A) R
  let pf := pullback.fst G.hom b
  let ps := pullback.snd G.hom b
  let t := (L.geometricScalarIso D m σ).hom
  let e := (scalarFieldIso σ).hom
  let ρ' := (scalarAlgebraEquiv D σ.symm).toAlgHom.comp ρ
  let x := geometricAlgebraPoint D R S ρ f
  let y := geometricAlgebraPoint D R S ρ' f
  have hf : t ≫ pf = pf := L.geometricScalarIso_fst D m σ
  have hs : t ≫ ps = ps ≫ e := L.geometricScalarIso_snd D m σ
  have hx : x ≫ pf = Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) :=
    geometricAlgebraPoint_fst D R S ρ f
  have hy : y ≫ pf = Spec.map (CommRingCat.ofHom (ρ'.comp f).toRingHom) :=
    geometricAlgebraPoint_fst D R S ρ' f
  have hxs : x ≫ ps = 𝟙 _ := geometricAlgebraPoint_snd D R S ρ f
  have hys : y ≫ ps = 𝟙 _ := geometricAlgebraPoint_snd D R S ρ' f
  have he : Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) =
      e ≫ Spec.map (CommRingCat.ofHom (ρ'.comp f).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map
        (CommRingCat.ofHom (((scalarAlgebraEquiv D σ.symm).toAlgHom.comp ρ).comp f).toRingHom)
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact (σ.apply_symm_apply (ρ (f z))).symm
  apply pullback.hom_ext
  · calc
      (x ≫ t) ≫ pf = x ≫ (t ≫ pf) := Category.assoc _ _ _
      _ = x ≫ pf := congrArg (fun q => x ≫ q) hf
      _ = Spec.map (CommRingCat.ofHom (ρ.comp f).toRingHom) := hx
      _ = e ≫ Spec.map (CommRingCat.ofHom (ρ'.comp f).toRingHom) := he
      _ = e ≫ (y ≫ pf) := congrArg (fun q => e ≫ q) hy.symm
      _ = (e ≫ y) ≫ pf := (Category.assoc _ _ _).symm
  · calc
      (x ≫ t) ≫ ps = x ≫ (t ≫ ps) := Category.assoc _ _ _
      _ = x ≫ (ps ≫ e) := congrArg (fun q => x ≫ q) hs
      _ = (x ≫ ps) ≫ e := (Category.assoc _ _ _).symm
      _ = (𝟙 _) ≫ e := congrArg (fun q => q ≫ e) hxs
      _ = e := Category.id_comp _
      _ = e ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = e ≫ (y ≫ ps) := congrArg (fun q => e ≫ q) hys.symm
      _ = (e ≫ y) ≫ ps := (Category.assoc _ _ _).symm

/-- All reflected values transform by their precise inverse residue map. -/
theorem scalarComponentEquiv_reflection_value (m j : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S] :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ)
      (p : L.TensorReflectionPoint D.uniformizer j D.uniformizer_irreducible.ne_zero S),
    L.scalarComponentEquiv D m σ
      (L.geometricComponentClass D m
        (L.geometricReflectionPoint D m j S ρ p (closedPoint (AlgebraicClosure κ)))) =
      L.geometricComponentClass D m
        (L.geometricReflectionPoint D m j S
          ((scalarAlgebraEquiv D σ.symm).toAlgHom.comp ρ) p
            (closedPoint (AlgebraicClosure κ))) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ p
  rw [scalarComponentEquiv_class]
  have h := L.geometricScalarIso_evaluation D m σ S ρ
    (L.isometryAlgebraMap D m S
      (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero p))
  have hx := congrArg (fun f : Spec (CommRingCat.of (AlgebraicClosure κ)) ⟶
      L.geometricFiber D m => f (closedPoint (AlgebraicClosure κ))) h
  have hz : (scalarFieldIso σ).hom (closedPoint (AlgebraicClosure κ)) =
      closedPoint (AlgebraicClosure κ) := Subsingleton.elim _ _
  change L.geometricComponentClass D m _ = _
  change (L.geometricScalarIso D m σ).hom
    (L.geometricReflectionPoint D m j S ρ p (closedPoint (AlgebraicClosure κ))) = _ at hx
  change (L.geometricScalarIso D m σ).hom
    (L.geometricReflectionPoint D m j S ρ p (closedPoint (AlgebraicClosure κ))) =
      L.geometricReflectionPoint D m j S
        ((scalarAlgebraEquiv D σ.symm).toAlgHom.comp ρ) p
          ((scalarFieldIso σ).hom (closedPoint (AlgebraicClosure κ))) at hx
  rw [hz] at hx
  exact congrArg (L.geometricComponentClass D m) hx

/-- Every supported canonical topological reflection class is fixed by the
residue-field automorphism, from all-target independence. -/
theorem scalarComponentEquiv_canonical (m j : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (hj : j ∈ L.residualIndices D) :
    L.scalarComponentEquiv D m σ (L.canonicalSourceReflectionClass D m j hj) =
      L.canonicalSourceReflectionClass D m j hj := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  unfold canonicalSourceReflectionClass
  rw [scalarComponentEquiv_reflection_value]
  exact L.reflection_component_eq_canonical D m j hj A _ _ _

/-- Canonical reflected element in same finite abstract group is fixed as an
element, without assuming a group automorphism certificate. -/
theorem scalarComponentGroupEquiv_reflection (m j : ℕ)
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (hj : j ∈ L.residualIndices D) :
    L.scalarComponentGroupEquiv D m σ (L.reflectionComponentElement D m j hj) =
      L.reflectionComponentElement D m j hj := by
  apply (L.componentClassesEquiv D m).injective
  rw [scalarComponentGroupEquiv_classes, reflectionComponentElement_class,
    scalarComponentEquiv_canonical]

end Reflections
end BasedLattice
end LocalDensityMass
