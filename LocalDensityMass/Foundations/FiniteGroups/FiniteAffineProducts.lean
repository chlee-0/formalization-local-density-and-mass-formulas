import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Finite products over an affine scheme are affine and locally of
finite type when their factors are. Empty support is the same base. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory
namespace LocalDensityMass.FiniteAffineProduct
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (S : Scheme.{u})

def object : (n : ℕ) → (Fin n → Over S) → Over S
  | 0, _ => 𝟙_ (Over S)
  | n+1, H => H 0 ⊗ object n (fun i => H i.succ)

def projection : ∀ (n : ℕ) (H : Fin n → Over S) (i : Fin n), object S n H ⟶ H i
  | 0, _, i => Fin.elim0 i
  | n+1, H, i => Fin.cases (CartesianMonoidalCategory.fst _ _)
      (fun j => CartesianMonoidalCategory.snd _ _ ≫ projection n (fun k => H k.succ) j) i

def lift : ∀ (n : ℕ) (H : Fin n → Over S) (X : Over S) (_f : ∀ i, X ⟶ H i), X ⟶ object S n H
  | 0, _, X, _ => CartesianMonoidalCategory.toUnit X
  | n+1, H, X, f => CartesianMonoidalCategory.lift (f 0) (lift n (fun i => H i.succ) X (fun i => f i.succ))

theorem lift_projection (n : ℕ) (H : Fin n → Over S) (X : Over S) (f : ∀ i, X ⟶ H i) (i : Fin n) :
    lift S n H X f ≫ projection S n H i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      change CartesianMonoidalCategory.lift (f 0)
        (lift S n (fun j => H j.succ) X (fun j => f j.succ)) ≫
          CartesianMonoidalCategory.fst _ _ = f 0
      exact CartesianMonoidalCategory.lift_fst _ _
    | succ i =>
      change CartesianMonoidalCategory.lift (f 0)
        (lift S n (fun j => H j.succ) X (fun j => f j.succ)) ≫
          (CartesianMonoidalCategory.snd _ _ ≫ projection S n (fun j => H j.succ) i) = f i.succ
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun a => a ≫ projection S n (fun j => H j.succ) i)
          (CartesianMonoidalCategory.lift_snd _ _)).trans
          (ih (fun j => H j.succ) (fun j => f j.succ) i))

theorem lift_unique (n : ℕ) (H : Fin n → Over S) (X : Over S) (f : ∀ i, X ⟶ H i)
    (a : X ⟶ object S n H) (ha : ∀ i, a ≫ projection S n H i = f i) : a = lift S n H X f := by
  induction n with
  | zero => exact @Subsingleton.elim (X ⟶ 𝟙_ (Over S)) inferInstance _ _
  | succ n ih =>
    change X ⟶ H 0 ⊗ object S n (fun i => H i.succ) at a
    change a = CartesianMonoidalCategory.lift (f 0)
      (lift S n (fun i => H i.succ) X (fun i => f i.succ))
    apply CartesianMonoidalCategory.hom_ext
    · exact (show a ≫ CartesianMonoidalCategory.fst _ _ = f 0 from ha 0).trans
        (CartesianMonoidalCategory.lift_fst _ _).symm
    · exact (ih (fun i => H i.succ) (fun i => f i.succ)
        (a ≫ CartesianMonoidalCategory.snd _ _) (fun i =>
          (Category.assoc _ _ _).trans (show a ≫
            (CartesianMonoidalCategory.snd _ _ ≫ projection S n (fun j => H j.succ) i) =
              f i.succ from ha i.succ))).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm

def fanIsLimit (n : ℕ) (H : Fin n → Over S) :
    IsLimit (Fan.mk (object S n H) (projection S n H)) :=
  mkFanLimit _ (fun c => lift S n H c.pt c.proj)
    (fun c i => lift_projection S n H c.pt c.proj i)
    (fun c a ha => lift_unique S n H c.pt c.proj a ha)

/-- Constructed binary-pullback product has the geometric properties. -/
theorem object_properties [IsAffine S] (n : ℕ) (H : Fin n → Over S)
    (hA : ∀ i, IsAffine (H i).left) (hF : ∀ i, LocallyOfFiniteType (H i).hom) :
    IsAffine (object S n H).left ∧ LocallyOfFiniteType (object S n H).hom := by
  induction n with
  | zero =>
    change IsAffine S ∧ LocallyOfFiniteType (𝟙 S)
    exact ⟨inferInstance,inferInstance⟩
  | succ n ih =>
    obtain ⟨hAt,hFt⟩ := ih (fun i => H i.succ) (fun i => hA i.succ) (fun i => hF i.succ)
    letI : IsAffine (H 0).left := hA 0
    letI : IsAffine ((𝟭 Scheme).obj (H 0).left) := hA 0
    letI := hF 0
    letI : IsAffine (object S n (fun i => H i.succ)).left := hAt
    letI : IsAffine ((𝟭 Scheme).obj (object S n (fun i => H i.succ)).left) := hAt
    letI := hFt
    letI : IsAffine ((Functor.fromPUnit S).obj (H 0).right) := inferInstanceAs (IsAffine S)
    letI : IsAffineHom (H 0).hom := isAffineHom_of_isAffine (H 0).hom
    change IsAffine (pullback (H 0).hom (object S n (fun i => H i.succ)).hom) ∧
      LocallyOfFiniteType (pullback.fst (H 0).hom (object S n (fun i => H i.succ)).hom ≫ (H 0).hom)
    exact ⟨inferInstance,inferInstance⟩

/-- The same categorical product inherits these properties by its Fan-IsLimit comparison, including empty finite index types. -/
theorem properties [IsAffine S] {I : Type} [Finite I] (H : I → Over S)
    (hA : ∀ i, IsAffine (H i).left) (hF : ∀ i, LocallyOfFiniteType (H i).hom) :
    IsAffine (∏ᶜ H).left ∧ LocallyOfFiniteType (∏ᶜ H).hom := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let Hf := H ∘ e
  let j : (∏ᶜ Hf) ≅ object S (Fintype.card I) Hf :=
    limit.isoLimitCone ⟨Fan.mk _ (projection S _ Hf),fanIsLimit S _ Hf⟩
  let k := (Pi.reindex e H).symm.trans j
  obtain ⟨hAf,hFf⟩ := object_properties S _ Hf (fun i => hA (e i)) (fun i => hF (e i))
  letI := hAf
  letI := hFf
  let f := ((Over.forget S).mapIso k).hom
  letI : IsAffine ((Over.forget S).obj (object S (Fintype.card I) Hf)) := hAf
  have hAprod : IsAffine (∏ᶜ H).left := IsAffine.of_isIso f
  refine ⟨hAprod,?_⟩
  have hw : k.hom.left ≫ (object S (Fintype.card I) Hf).hom = (∏ᶜ H).hom := Over.w k.hom
  rw [← hw]
  exact inferInstanceAs (LocallyOfFiniteType (f ≫ (object S (Fintype.card I) Hf).hom))
end LocalDensityMass.FiniteAffineProduct
