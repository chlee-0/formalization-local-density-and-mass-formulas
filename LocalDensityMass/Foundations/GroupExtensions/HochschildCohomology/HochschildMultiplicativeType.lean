import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildCobarIso
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildExactnessDescent
import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildFlatBaseChange
import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.MultiplicativeTypeCover

/-! Degree-one and degree-two Hochschild vanishing in Conrad, Remark B.2.4.
These are the coefficient-group calculations used by Corollary B.2.6 in
the proof of Corollary B.3.5, used for the odd-prime lift.
The coordinate Hopf algebra presents the affine group through relative spectrum.
On each member of the splitting family it is isomorphic to the group algebra
of the corresponding character group.
-/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.HochschildDescent

universe u v

/-- The split group-algebra calculation in Conrad, Remark B.2.4.
For `B = A[M]`, with cochains `C⁰ = V` and `Cⁿ⁺¹ = Cⁿ ⊗[A] B`, exactness
in degree one says that every `z ∈ C¹` with `d¹ z = 0` is `d⁰ y` for some
`y ∈ C⁰`. In degree two it says that every `z ∈ C²` with `d² z = 0` is
`d¹ y` for some `y ∈ C¹`. The reverse implications are the cobar identities
`d¹ d⁰ = 0` and `d² d¹ = 0`. -/
def GroupAlgebraCobarExact : Prop :=
  ∀ (A M : Type u) (V : Type (max u v)) [CommRing A] [CommGroup M]
    [AddCommGroup V] [Module A V] [Comodule A (MonoidAlgebra A M) V],
    Function.Exact (d0 (A := A) (B := MonoidAlgebra A M) (V := V)) d1 ∧
      Function.Exact (d1 (A := A) (B := MonoidAlgebra A M) (V := V)) d2

theorem exact_of_isSplit
    (splitVanishing_of_upstream : GroupAlgebraCobarExact.{u, v})
    {A : Type u} [CommRing A] {H : CommHopfAlgCat.{u} A}
    {V : Type (max u v)} [AddCommGroup V] [Module A V] [Comodule A H V]
    (hH : IsSplit H) :
    Function.Exact (d0 (A := A) (B := H) (V := V)) d1 ∧
      Function.Exact (d1 (A := A) (B := H) (V := V)) d2 := by
  obtain ⟨M, ⟨e⟩⟩ := hH
  let f : H ≃ₐc[A] MonoidAlgebra A M := CommHopfAlgCat.ofIso e
  letI splitComodule := Comodule.Corestrict (M := V) f.toBialgHom.toCoalgHom
  exact (exact_iff_of_bialgEquiv (V := V) f).mpr (splitVanishing_of_upstream A M V)

variable {A B : Type*} [CommRing A] [CommRing B] [Bialgebra A B]
  {V : Type*} [AddCommGroup V] [Module A V] [Comodule A B V]

/-- Proposition B.2.2 in degree one, in its exactness form. -/
theorem baseChange_exact_one_iff (S : Type*) [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    Function.Exact (d0 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V)) d1 ↔
      Function.Exact (d0 (A := A) (B := B) (V := V)) d1 := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (baseChange_d0 (A := A) (B := B) (V := V) S).symm
    (baseChange_d1 (A := A) (B := B) (V := V) S).symm).trans
      (Module.FaithfullyFlat.lTensor_exact_iff_exact A S _ _)

/-- Proposition B.2.2 in degree two, in its exactness form. -/
theorem baseChange_exact_two_iff (S : Type*) [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    Function.Exact (d1 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V)) d2 ↔
      Function.Exact (d1 (A := A) (B := B) (V := V)) d2 := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  letI cochainsOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI cochainsTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI cochainsThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  let f : C1 A B V →ₗ[A] C2 A B V := d1
  let g : C2 A B V →ₗ[A] C3 A B V := d2
  have hcomparison :
      Function.Exact (d1 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V)) d2 ↔
        Function.Exact (f.lTensor S) (g.lTensor S) :=
    Function.Exact.iff_of_ladder_linearEquiv
      (baseChange_d1 (A := A) (B := B) (V := V) S).symm
      (baseChange_d2 (A := A) (B := B) (V := V) S).symm
  have hreflect : Function.Exact (f.lTensor S) (g.lTensor S) ↔ Function.Exact f g :=
    Module.FaithfullyFlat.lTensor_exact_iff_exact A S f g
  exact hcomparison.trans hreflect

private theorem exact_after_split_baseChange
    (splitVanishing_of_upstream : GroupAlgebraCobarExact.{u, v})
    {A : Type u} [CommRing A] {H : CommHopfAlgCat.{u} A}
    {V : Type v} [AddCommGroup V] [Module A V] [Comodule A H V]
    (S : CommAlgCat.{u} A) (hS : IsSplit (TauCeti.CommHopfAlgCat.baseChange (K := S) H)) :
    Function.Exact ((d0 (A := A) (B := H) (V := V)).lTensor S) (d1.lTensor S) ∧
      Function.Exact ((d1 (A := A) (B := H) (V := V)).lTensor S) (d2.lTensor S) := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := H) (M := V) S
  have hs := exact_of_isSplit splitVanishing_of_upstream (V := S ⊗[A] V) hS
  refine ⟨?_, ?_⟩
  · exact (Function.Exact.iff_of_ladder_linearEquiv
      (baseChange_d0 (B := H) (V := V) S).symm (baseChange_d1 (B := H) (V := V) S).symm).mp hs.1
  · exact (Function.Exact.iff_of_ladder_linearEquiv
      (baseChange_d1 (B := H) (V := V) S).symm (baseChange_d2 (B := H) (V := V) S).symm).mp hs.2

/-- Every degree-one and degree-two cocycle of a multiplicative type group is
a coboundary, given the split group-algebra calculation in the same convention. -/
theorem multiplicativeType_cobar_exact
    (splitVanishing_of_upstream : GroupAlgebraCobarExact.{u, v})
    {A : Type u} [CommRing A] {H : CommHopfAlgCat.{u} A}
    {V : Type v} [AddCommGroup V] [Module A V] [Comodule A H V]
    (hH : IsMultiplicativeType H) :
    Function.Exact (d0 (A := A) (B := H) (V := V)) d1 ∧
      Function.Exact (d1 (A := A) (B := H) (V := V)) d2 := by
  obtain ⟨ι, hι, S, hflat, hlifts, hsplit⟩ := exists_finite_splitting_family hH
  letI finiteIndex := hι
  letI flatFactors (i : ι) : Module.Flat A (S i) := hflat i
  letI faithfullyFlatProduct : Module.FaithfullyFlat A (∀ i, S i) :=
    faithfullyFlat_pi_of_spectrum_cover (fun i => S i) hlifts
  letI cochainsOneGroup : AddCommGroup (C1 A H V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := H)
  letI cochainsTwoGroup : AddCommGroup (C2 A H V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A H V) (N := H)
  letI cochainsThreeGroup : AddCommGroup (C3 A H V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A H V) (N := H)
  let f₀ : V →ₗ[A] C1 A H V := d0
  let f₁ : C1 A H V →ₗ[A] C2 A H V := d1
  let f₂ : C2 A H V →ₗ[A] C3 A H V := d2
  refine ⟨exact_of_faithfullyFlat_pi (fun i => S i) f₀ f₁ ?_,
    exact_of_faithfullyFlat_pi (fun i => S i) f₁ f₂ ?_⟩
  · intro i
    exact (exact_after_split_baseChange splitVanishing_of_upstream (V := V)
      (S i) (hsplit i)).1
  · intro i
    exact (exact_after_split_baseChange splitVanishing_of_upstream (V := V)
      (S i) (hsplit i)).2

/-- Degree-one Hochschild vanishing for multiplicative type, expressed as
the existence of a coboundary witness. -/
theorem multiplicativeType_oneCocycle_isCoboundary
    (splitVanishing_of_upstream : GroupAlgebraCobarExact.{u, v})
    {A : Type u} [CommRing A] {H : CommHopfAlgCat.{u} A}
    {V : Type v} [AddCommGroup V] [Module A V] [Comodule A H V]
    (hH : IsMultiplicativeType H) (z : C1 A H V) (hz : d1 z = 0) :
    ∃ y : V, d0 y = z :=
  ((multiplicativeType_cobar_exact splitVanishing_of_upstream hH).1 z).mp hz

/-- Degree-two Hochschild vanishing for multiplicative type, expressed as
the existence of a coboundary witness. -/
theorem multiplicativeType_twoCocycle_isCoboundary
    (splitVanishing_of_upstream : GroupAlgebraCobarExact.{u, v})
    {A : Type u} [CommRing A] {H : CommHopfAlgCat.{u} A}
    {V : Type v} [AddCommGroup V] [Module A V] [Comodule A H V]
    (hH : IsMultiplicativeType H) (z : C2 A H V) (hz : d2 z = 0) :
    ∃ y : C1 A H V, d1 y = z :=
  ((multiplicativeType_cobar_exact splitVanishing_of_upstream hH).2 z).mp hz

end LocalDensityMass.Foundations.ConradB35.HochschildDescent
