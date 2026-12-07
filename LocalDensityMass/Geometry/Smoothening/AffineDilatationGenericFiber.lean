import LocalDensityMass.Geometry.Smoothening.AffineDilatationChain
import LocalDensityMass.Geometry.Smoothening.OrthogonalSmooth

/-! Generic fibers of the subgroup chains. The tensor maps are
F-linear and preserve both projections. Smoothness is transported from the
initial generic algebra. No termination or smoothening is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction
universe u
variable {A : Type u} [CommRing A]
variable (F : Type u) [Field F] [Algebra A F]
variable (R : Type u) [CommRing R] [Algebra A R]

/-- The literal generic-fiber object over Spec F. -/
abbrev genericFiber : Scheme :=
  pullback (affine (A := A) R).hom (Spec.map (CommRingCat.ofHom (algebraMap A F)))

/-- Algebraic smoothness of the tensor algebra gives geometric smoothness
of the pullback projection, with its right F-algebra structure. -/
theorem genericProjection_smooth :
    letI : Algebra F (R ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    Algebra.Smooth F (R ⊗[A] F) →
      Smooth (pullback.snd (affine (A := A) R).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F)))) := by
  letI : Algebra F (R ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  intro h
  letI := h
  haveI ht : Smooth (Spec.map (CommRingCat.ofHom (algebraMap F (R ⊗[A] F)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  change Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (Spec.map (CommRingCat.ofHom (algebraMap A F))))
  rw [← pullbackSpecIso_hom_snd A R F]
  exact MorphismProperty.comp_mem @Smooth _ _
    (SmoothOfRelativeDimension.smooth 0 (pullbackSpecIso A R F).hom) ht

namespace Chain
variable [IsDomain A] [IsDedekindDomain A] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (hk : Function.Surjective (algebraMap A k)) (π : A)
variable (hker : RingHom.ker (algebraMap A k) = Ideal.span ({π} : Set A)) (hπ : π ≠ 0)
variable (G : GroupAlgebra A)

/-- The checked chain RingEquiv is an F-algebra equivalence for the literal
right tensor scalars, rather than an independently chosen generic map. -/
def genericAlgebraEquiv (m : ℕ) :
    letI : Algebra F (G.carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra F ((stage F k K hk π hker hπ G m).carrier ⊗[A] F) :=
      Algebra.TensorProduct.rightAlgebra
    G.carrier ⊗[A] F ≃ₐ[F] (stage F k K hk π hker hπ G m).carrier ⊗[A] F := by
  letI : Algebra F (G.carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F ((stage F k K hk π hker hπ G m).carrier ⊗[A] F) :=
    Algebra.TensorProduct.rightAlgebra
  exact {
    __ := genericRingEquiv F k K hk π hker hπ G m
    commutes' := fun f => by
      change genericRingEquiv F k K hk π hker hπ G m (1 ⊗ₜ[A] f) = 1 ⊗ₜ[A] f
      rw [genericRingEquiv_tmul, map_one] }

/-- The Spec pullbacks are isomorphic along the finite comparison. -/
def genericSchemeIso (m : ℕ) :
    genericFiber (A := A) F (stage F k K hk π hker hπ G m).carrier ≅ genericFiber (A := A) F G.carrier :=
  pullbackSpecIso A (stage F k K hk π hker hπ G m).carrier F ≪≫
    Scheme.Spec.mapIso (genericRingEquiv F k K hk π hker hπ G m).toCommRingCatIso.op ≪≫
    (pullbackSpecIso A G.carrier F).symm

/-- The generic isomorphism preserves the fraction-field projection. -/
theorem genericSchemeIso_hom_snd (m : ℕ) :
    (genericSchemeIso F k K hk π hker hπ G m).hom ≫
      pullback.snd (affine (A := A) G.carrier).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F))) =
      pullback.snd (affine (A := A) (stage F k K hk π hker hπ G m).carrier).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F))) := by
  simp only [genericSchemeIso, affine, Over.mk_hom, Functor.mapIso_hom, Iso.op_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackSpecIso_inv_snd]
  change (pullbackSpecIso A (stage F k K hk π hker hπ G m).carrier F).hom ≫
    Spec.map (genericRingEquiv F k K hk π hker hπ G m).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp]
  have he : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : F →ₐ[A] G.carrier ⊗[A] F).toRingHom ≫
      (genericRingEquiv F k K hk π hker hπ G m).toCommRingCatIso.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        F →ₐ[A] (stage F k K hk π hker hπ G m).carrier ⊗[A] F).toRingHom := by
    apply CommRingCat.hom_ext
    ext f
    change genericRingEquiv F k K hk π hker hπ G m (1 ⊗ₜ[A] f) = 1 ⊗ₜ[A] f
    rw [genericRingEquiv_tmul, map_one]
  erw [he]
  exact pullbackSpecIso_hom_snd A _ F

/-- The same generic isomorphism lives over Spec F, with its structure maps. -/
def genericFiberOverIso (m : ℕ) :
    Over.mk (pullback.snd (affine (A := A) (stage F k K hk π hker hπ G m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) ≅
    Over.mk (pullback.snd (affine (A := A) G.carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) :=
  Over.isoMk (genericSchemeIso F k K hk π hker hπ G m)
    (genericSchemeIso_hom_snd F k K hk π hker hπ G m)

/-- The other projection is exactly the same finite-chain comparison. -/
theorem genericSchemeIso_hom_fst (m : ℕ) :
    (genericSchemeIso F k K hk π hker hπ G m).hom ≫
      pullback.fst (affine (A := A) G.carrier).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F))) =
      pullback.fst (affine (A := A) (stage F k K hk π hker hπ G m).carrier).hom
        (Spec.map (CommRingCat.ofHom (algebraMap A F))) ≫
          (comparison F k K hk π hker hπ G m).left := by
  simp only [genericSchemeIso, affine, Over.mk_hom, Functor.mapIso_hom, Iso.op_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackSpecIso_inv_fst]
  change (pullbackSpecIso A (stage F k K hk π hker hπ G m).carrier F).hom ≫
    Spec.map (genericRingEquiv F k K hk π hker hπ G m).toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp]
  have he : CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : G.carrier →ₐ[A] G.carrier ⊗[A] F).toRingHom ≫
      (genericRingEquiv F k K hk π hker hπ G m).toCommRingCatIso.hom =
      CommRingCat.ofHom (coordinateMap F k K hk π hker hπ G m).toRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
          (stage F k K hk π hker hπ G m).carrier →ₐ[A]
            (stage F k K hk π hker hπ G m).carrier ⊗[A] F).toRingHom := by
    apply CommRingCat.hom_ext
    ext r
    exact genericRingEquiv_tmul F k K hk π hker hπ G m r 1
  erw [he]
  rw [Spec.map_comp, ← Category.assoc]
  change ((pullbackSpecIso A (stage F k K hk π hker hπ G m).carrier F).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (stage F k K hk π hker hπ G m).carrier →+*
        (stage F k K hk π hker hπ G m).carrier ⊗[A] F))) ≫ _ = _
  rw [pullbackSpecIso_hom_fst A (stage F k K hk π hker hπ G m).carrier F]
  rfl

/-- Initial generic smoothness persists at every constructed finite stage. -/
theorem genericAlgebra_smooth (m : ℕ) :
    letI : Algebra F (G.carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra F ((stage F k K hk π hker hπ G m).carrier ⊗[A] F) :=
      Algebra.TensorProduct.rightAlgebra
    Algebra.Smooth F (G.carrier ⊗[A] F) →
      Algebra.Smooth F ((stage F k K hk π hker hπ G m).carrier ⊗[A] F) := by
  letI : Algebra F (G.carrier ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F ((stage F k K hk π hker hπ G m).carrier ⊗[A] F) :=
    Algebra.TensorProduct.rightAlgebra
  intro h
  letI := h
  exact Algebra.Smooth.of_equiv (genericAlgebraEquiv F k K hk π hker hπ G m)

/-- Every literal generic-fiber projection is smooth when the initial one is. -/
theorem genericProjection_smooth (m : ℕ)
    (hG : Smooth (pullback.snd (affine (A := A) G.carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F))))) :
    Smooth (pullback.snd (affine (A := A) (stage F k K hk π hker hπ G m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) := by
  rw [← genericSchemeIso_hom_snd F k K hk π hker hπ G m]
  exact MorphismProperty.comp_mem @Smooth _ _
    (SmoothOfRelativeDimension.smooth 0 (genericSchemeIso F k K hk π hker hπ G m).hom) hG

end Chain
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsDedekindDomain A] {n : ℕ}
variable (H : Matrix (Fin n) (Fin n) A)
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
variable (k K : Type u) [Field k] [Algebra A k] [Field K] [Algebra A K]
  [Algebra k K] [IsScalarTower A k K] [Fintype k] [Algebra.IsAlgebraic k K]
variable (π : A) (hπ : π ≠ 0)
local instance coordinateCommRing : CommRing (CoordinateRing H F) := Ideal.Quotient.commRing _

/-- The first full-center tensor comparison also preserves right F scalars. -/
def genericAlgebraEquiv :
    letI : Algebra F (CoordinateRing H F ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra F (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    CoordinateRing H F ⊗[A] F ≃ₐ[F] Ring H F k K π ⊗[A] F := by
  letI : Algebra F (CoordinateRing H F ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  exact {
    __ := genericRingEquiv H F k K π hπ
    commutes' := fun f => by
      change genericRingEquiv H F k K π hπ (1 ⊗ₜ[A] f) = 1 ⊗ₜ[A] f
      rw [genericRingEquiv_tmul, map_one] }

include hπ in
omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- The first geometric-center step has a smooth generic algebra,
derived from the bilinear Gram correction and tensor maps. -/
theorem genericAlgebra_smooth (hH : H.transpose = H)
    (hdet : (H.map (algebraMap A F)).det ≠ 0) (h2 : (2 : F) ≠ 0) :
    letI : Algebra F (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
    Algebra.Smooth F (Ring H F k K π ⊗[A] F) := by
  letI : Algebra F (CoordinateRing H F ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra F (Ring H F k K π ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  let e : F ⊗[A] CoordinateRing H F ≃ₐ[F] CoordinateRing H F ⊗[A] F := {
    __ := (Algebra.TensorProduct.comm A F (CoordinateRing H F)).toRingEquiv
    commutes' := fun _ => rfl }
  letI := NaiveOrthogonal.flatClosure_tensor_smooth H F hH hdet h2
  letI := Algebra.Smooth.of_equiv e
  exact Algebra.Smooth.of_equiv (genericAlgebraEquiv H F k K π hπ)

end LocalDensityMass.NaiveOrthogonal.FlatGroup.EtaleReduction.FullDilatation

namespace LocalDensityMass.BasedLattice
open NaiveOrthogonal.FlatGroup.EtaleReduction AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] Over.cartesianMonoidalCategory

/-- Every stage has a smooth generic algebra. No generic-smoothness
or stage certificate is supplied. Rank zero and arbitrary ramification are retained. -/
theorem geometricDilatationStage_genericAlgebra_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra F ((L.geometricDilatationStage D m).carrier ⊗[A] F) :=
      Algebra.TensorProduct.rightAlgebra
    Algebra.Smooth F ((L.geometricDilatationStage D m).carrier ⊗[A] F) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := κ) (A := AlgebraicClosure κ) (fun _ => rfl)
  letI : CommRing (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer) :=
    Ideal.Quotient.commRing _
  letI : GrpObj (affine (A := A)
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)) :=
      L.geometricFullCenterDilatationGroup D
  let G : GroupAlgebra A := GroupAlgebra.ofRing
    (FullDilatation.Ring L.gram F κ (AlgebraicClosure κ) D.uniformizer)
  have h2 : (2 : F) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (IsFractionRing.injective A F).ne (by norm_num : (2 : A) ≠ 0)
  have hG := FullDilatation.genericAlgebra_smooth L.gram F κ (AlgebraicClosure κ)
    D.uniformizer D.uniformizer_irreducible.ne_zero L.gram_symmetric.eq L.generic_det_ne_zero h2
  exact Chain.genericAlgebra_smooth F κ (AlgebraicClosure κ) D.reduction_surjective
    D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero G m hG

/-- The fraction-field pullback projection is smooth at every stage. -/
theorem geometricDilatationStage_genericProjection_smooth
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    Smooth (pullback.snd (affine (A := A) (L.geometricDilatationStage D m).carrier).hom
      (Spec.map (CommRingCat.ofHom (algebraMap A F)))) :=
  AffineEtaleReduction.genericProjection_smooth F (L.geometricDilatationStage D m).carrier
    (L.geometricDilatationStage_genericAlgebra_smooth D m)

end LocalDensityMass.BasedLattice
