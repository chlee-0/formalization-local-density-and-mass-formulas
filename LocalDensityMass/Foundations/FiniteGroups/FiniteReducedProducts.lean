import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteAffineProducts
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic

/-! Finite affine products over the finite residue field are reduced.
Tensor/Spec/base isomorphisms and empty base unit are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
universe u
namespace LocalDensityMass.FiniteReducedProduct
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Fintype k]

def tensorSpecIso (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] :
    AffineEtaleReduction.affine (A := k) (R ⊗[k] S) ≅
      AffineEtaleReduction.affine (A := k) R ⊗ AffineEtaleReduction.affine (A := k) S :=
  Over.isoMk (pullbackSpecIso k R S).symm (by
    change (pullbackSpecIso k R S).inv ≫ pullback.fst _ _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Spec.map (CommRingCat.ofHom (algebraMap k (R ⊗[k] S)))
    rw [← Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
    rfl)

/-- The whole affine product is reduced, via its mixed tensor ring. -/
theorem binary_reduced (X Y : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine X.left] [IsAffine Y.left] [IsReduced X.left] [IsReduced Y.left] :
    IsReduced (X ⊗ Y).left := by
  let R := NaiveOrthogonal.globalRing X
  let S := NaiveOrthogonal.globalRing Y
  letI : _root_.IsReduced R := inferInstance
  letI : _root_.IsReduced S := inferInstance
  letI : _root_.IsReduced (R ⊗[k] S) := FiniteFieldReducedTensor.reduced k R S
  let e := ((ComponentAffine.globalIso X) ⊗ᵢ (ComponentAffine.globalIso Y)).trans
    (tensorSpecIso k R S).symm
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := k) (R ⊗[k] S))) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (R ⊗[k] S))))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).hom

theorem object_reduced (n : ℕ) (H : Fin n → Over (NaiveOrthogonal.Base (A := k)))
    (hA : ∀ i, IsAffine (H i).left) (hF : ∀ i, LocallyOfFiniteType (H i).hom)
    (hR : ∀ i, IsReduced (H i).left) :
    IsReduced (FiniteAffineProduct.object (NaiveOrthogonal.Base (A := k)) n H).left := by
  induction n with
  | zero => exact inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
  | succ n ih =>
    let T := FiniteAffineProduct.object (NaiveOrthogonal.Base (A := k)) n (fun i => H i.succ)
    letI : IsAffine T.left := (FiniteAffineProduct.object_properties _ n (fun i => H i.succ)
      (fun i => hA i.succ) (fun i => hF i.succ)).1
    letI : IsReduced T.left := ih (fun i => H i.succ) (fun i => hA i.succ)
      (fun i => hF i.succ) (fun i => hR i.succ)
    letI := hA 0
    letI := hR 0
    exact binary_reduced k (H 0) T

/-- Same categorical product inherits true reducedness, including empty support. -/
theorem reduced {I : Type} [Finite I] (H : I → Over (NaiveOrthogonal.Base (A := k)))
    (hA : ∀ i, IsAffine (H i).left) (hF : ∀ i, LocallyOfFiniteType (H i).hom)
    (hR : ∀ i, IsReduced (H i).left) : IsReduced (∏ᶜ H).left := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let Hf := H ∘ e
  let j : (∏ᶜ Hf) ≅ FiniteAffineProduct.object (NaiveOrthogonal.Base (A := k)) (Fintype.card I) Hf :=
    limit.isoLimitCone ⟨Fan.mk _ (FiniteAffineProduct.projection _ _ Hf),FiniteAffineProduct.fanIsLimit _ _ Hf⟩
  let a := (Pi.reindex e H).symm.trans j
  letI := object_reduced k _ Hf (fun i => hA (e i)) (fun i => hF (e i)) (fun i => hR (e i))
  letI : IsReduced ((Over.forget _).obj (FiniteAffineProduct.object (NaiveOrthogonal.Base (A := k)) (Fintype.card I) Hf)) :=
    object_reduced k _ Hf (fun i => hA (e i)) (fun i => hF (e i)) (fun i => hR (e i))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso a).hom

end LocalDensityMass.FiniteReducedProduct
