import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange

/-! Named pullback comparison for the reflection open. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (T : Type u) [CommRing T] [Algebra A T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "f" => L.reflectionOpenProjection D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A T))

/-- Flip the two legs before applying the tensor Spec comparison. -/
def reflectionRawPullbackIso :
    pullback f g ≅ Spec (CommRingCat.of (T ⊗[A] R)) :=
  (pullbackSymmetry f g) ≪≫ pullbackSpecIso A T R

/-- The forward comparison keeps the entire reflection-coordinate leg. -/
theorem reflectionRawPullbackIso_hom_reflection :
    (L.reflectionRawPullbackIso D i T).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight («R» := A) (A := T) (B := R)).toRingHom) =
      pullback.fst f g := by
  change ((pullbackSymmetry f g).hom ≫ (pullbackSpecIso A T R).hom) ≫ _ = _
  unfold reflectionOpenProjection reflectionOpenScheme
  rw [AlgHom.toRingHom_eq_coe, Category.assoc, pullbackSpecIso_hom_snd, pullbackSymmetry_hom_comp_snd]

/-- The forward comparison keeps the literal receiving T-algebra structure. -/
theorem reflectionRawPullbackIso_hom_scalar :
    (L.reflectionRawPullbackIso D i T).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] R))) =
      pullback.snd f g := by
  change ((pullbackSymmetry f g).hom ≫ (pullbackSpecIso A T R).hom) ≫ _ = _
  unfold reflectionOpenProjection reflectionOpenScheme
  rw [Category.assoc, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]

/-- The inverse comparison retains the same entire reflection-coordinate map. -/
theorem reflectionRawPullbackIso_inv_reflection :
    (L.reflectionRawPullbackIso D i T).inv ≫ pullback.fst f g =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight («R» := A) (A := T) (B := R)).toRingHom) := by
  change ((pullbackSpecIso A T R).inv ≫ (pullbackSymmetry f g).inv) ≫ _ = _
  unfold reflectionOpenProjection reflectionOpenScheme
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl

/-- The inverse comparison retains the receiving scalar leg. -/
theorem reflectionRawPullbackIso_inv_scalar :
    (L.reflectionRawPullbackIso D i T).inv ≫ pullback.snd f g =
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] R))) := by
  change ((pullbackSpecIso A T R).inv ≫ (pullbackSymmetry f g).inv) ≫ _ = _
  unfold reflectionOpenProjection reflectionOpenScheme
  rw [Category.assoc, pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']

/-- The same comparison lies over the receiving Spec T, without a scalar certificate. -/
def reflectionRawPullbackOverIso :
    Over.mk (pullback.snd f g) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] R)))) :=
  Over.isoMk (L.reflectionRawPullbackIso D i T)
    (L.reflectionRawPullbackIso_hom_scalar D i T)

/-- Passing to Over keeps the entire forward scheme map. -/
theorem reflectionRawPullbackOverIso_hom_left :
    (L.reflectionRawPullbackOverIso D i T).hom.left =
      (L.reflectionRawPullbackIso D i T).hom := rfl

/-- Passing to Over keeps the entire inverse scheme map. -/
theorem reflectionRawPullbackOverIso_inv_left :
    (L.reflectionRawPullbackOverIso D i T).inv.left =
      (L.reflectionRawPullbackIso D i T).inv := rfl

end LocalDensityMass.BasedLattice
