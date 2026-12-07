import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.BigCellTangentSplitting
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DerivationTransport

/-! # The big cell at the identity (background for Milne 17.61(a))

For a cocharacter `l` of `G = Spec H`, write `U⁻ = U(l⁻¹)` and `P = P(l)` with their whole
defining Hopf ideals, and `μ* = (mk ⊗ mk) ∘ Δ : H → O(U⁻) ⊗ O(P)` for the multiplication
`U⁻ × P → G`.

* `exists_derivation_comp_bigCellComul_unipotentOpposite_parabolic` (any commutative ring `R`):
 every derivation `D : H → L` along the counit is `D' ∘ μ*` for a derivation `D'` of
 `O(U⁻) ⊗ O(P)` along `ε ⊗ ε` (tangent surjectivity of `μ` at `(e, e)`).
* `formallySmooth_bigCell_localization_unipotentOpposite_parabolic` (`K` a field): the local ring
 of `O(U⁻) ⊗ O(P)` at the kernel of `ε ⊗ ε` is formally smooth over `H` (local formal
 smoothness at the identity).
 CONDITIONAL: the premises `K → H` formally smooth and essentially of finite type (smooth `G`)
 and `K → O(U⁻)`, `K → O(P)` formally smooth are explicit instance
 arguments.
The local criterion applies without reductivity or connectedness hypotheses.
-/

open TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section BigCell

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- The counit vanishes on the whole defining ideal of `U(l⁻¹)`. -/
theorem counit_eq_zero_of_mem_unipotentOpposite (l : H →ₐc[R] LaurentPolynomial R) :
    ∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal,
      Coalgebra.counit (R := R) x = 0 :=
  fun _ hx => TauCeti.HopfIdeal.counit_eq_zero _ (TauCeti.HopfIdeal.mem_toIdeal.mp hx)

/-- The counit vanishes on the whole defining ideal of `P(l)`. -/
theorem counit_eq_zero_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    ∀ x ∈ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal,
      Coalgebra.counit (R := R) x = 0 :=
  fun _ hx => TauCeti.HopfIdeal.counit_eq_zero _ (TauCeti.HopfIdeal.mem_toIdeal.mp hx)

/-- `exists_derivation_split_unipotentOpposite_parabolic` with the underlying ideals. -/
theorem exists_derivation_split_unipotentOpposite_parabolic_toIdeal
    (l : H →ₐc[R] LaurentPolynomial R)
    {L : Type*} [CommRing L] [Algebra R L] [Algebra H L]
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (Coalgebra.counit (R := R) x))
    (D : Derivation R H L) :
    ∃ Dm Dp : Derivation R H L, D = Dm + Dp ∧
      (∀ x ∈ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal, Dm x = 0) ∧
      (∀ x ∈ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal, Dp x = 0) := by
  obtain ⟨Dm, Dp, hD, hm, hp⟩ := exists_derivation_split_unipotentOpposite_parabolic l hL D
  exact ⟨Dm, Dp, hD, fun x hx => hm x (TauCeti.HopfIdeal.mem_toIdeal.mp hx),
    fun x hx => hp x (TauCeti.HopfIdeal.mem_toIdeal.mp hx)⟩

/-- **Tangent surjectivity of `μ : U(l⁻¹) × P(l) → G` at the identity.** Every derivation of
`H` along the counit factors as `D' ∘ μ*` with `D'` a derivation of `O(U(l⁻¹)) ⊗ O(P(l))` along
`ε ⊗ ε`. Any commutative ring `R`; whole defining ideals. -/
theorem exists_derivation_comp_bigCellComul_unipotentOpposite_parabolic
    (l : H →ₐc[R] LaurentPolynomial R)
    {L : Type*} [CommRing L] [Algebra R L] [Algebra H L]
    [Algebra ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) L]
    (hB : ∀ y, algebraMap ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[R] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)) L y =
      algebraMap R L (bigCellCounit _ _ (counit_eq_zero_of_mem_unipotentOpposite l)
        (counit_eq_zero_of_mem_parabolic l) y))
    (hL : ∀ x : H, algebraMap H L x = algebraMap R L (Coalgebra.counit (R := R) x))
    (D : Derivation R H L) :
    ∃ D' : Derivation R ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[R] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)) L,
      ∀ x : H, D' (bigCellComul
        (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
        (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal x) = D x := by
  obtain ⟨Dm, Dp, hD, hm, hp⟩ := exists_derivation_split_unipotentOpposite_parabolic_toIdeal l hL D
  obtain ⟨D', hD'⟩ := exists_derivation_comp_bigCellComul _ _
    (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l) hB hL
    Dm Dp hm hp
  exact ⟨D', fun x => by rw [hD', hD, Derivation.add_apply]⟩

end BigCell

section LocalSmoothness

attribute [local instance] RingHom.ker_isPrime

universe u

variable {K : Type u} {H : Type*} [Field K] [CommRing H] [_root_.HopfAlgebra K H]

/-- **Local formal smoothness of `μ : U(l⁻¹) × P(l) → G` at the identity.**
For a field `K`,
if `H`, `O(U(l⁻¹))` and `O(P(l))` are formally smooth over `K` and `H` is essentially of finite
type, then the local ring `S` of `O(U(l⁻¹)) ⊗[K] O(P(l))` at the kernel of `ε ⊗ ε` is formally
smooth over `H` through `μ*`. -/
theorem formallySmooth_bigCell_localization_unipotentOpposite_parabolic
    (l : H →ₐc[K] LaurentPolynomial K)
    [Algebra.FormallySmooth K H] [Algebra.EssFiniteType K H]
    [Algebra.FormallySmooth K
      (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal)]
    [Algebra.FormallySmooth K (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)]
    (S : Type*) [CommRing S]
    [Algebra ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[K]
      (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) S] [Algebra K S]
    [IsScalarTower K ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
      l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
      l).toIdeal)) S]
    [IsLocalization.AtPrime S (RingHom.ker (bigCellCounit _ _
      (counit_eq_zero_of_mem_unipotentOpposite l) (counit_eq_zero_of_mem_parabolic l)))] :
    letI : Algebra H S := ((algebraMap ((H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal)) S).comp
      (bigCellComul (R := K) (BialgHom.unipotentDefiningHopfIdeal l.oppositeCocharacter).toIdeal
        (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal :
        H →+* (H ⧸ (BialgHom.unipotentDefiningHopfIdeal
        l.oppositeCocharacter).toIdeal) ⊗[K] (H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal
        l).toIdeal))).toAlgebra
    Algebra.FormallySmooth H S :=
  formallySmooth_bigCell_localization _ _ (counit_eq_zero_of_mem_unipotentOpposite l)
    (counit_eq_zero_of_mem_parabolic l)
    (fun _ _ _ _ hL D => exists_derivation_split_unipotentOpposite_parabolic_toIdeal l hL D) S

end LocalSmoothness

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
