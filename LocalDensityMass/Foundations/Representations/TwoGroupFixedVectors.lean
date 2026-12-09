import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian

/-! Finite two-group orbit arguments for genuine linear representations.
No triangularization or scheme-unipotence certificate is assumed. -/
noncomputable section
open Module
namespace LocalDensityMass.TwoGroupFixedVectors
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : G →* Module.End k V)

/-- The represented operators act on the full underlying vector set. -/
def pointAction : MulAction G V where
  smul g v := ρ g v
  one_smul v := by change ρ 1 v = v; rw [map_one]; rfl
  mul_smul g h v := by change ρ (g*h) v = ρ g (ρ h v); rw [map_mul]; rfl

/-- On a nonzero finite vector space in characteristic two, an 2-group representation has a nonzero fixed vector. -/
theorem finite_field_fixed [Finite k] [CharP k 2] [Module.Finite k V] [Nontrivial V]
    (hG : IsPGroup 2 G) : ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  letI : Fintype k := Fintype.ofFinite k
  letI : Finite V := Module.finite_of_finite k
  letI : Fintype V := Fintype.ofFinite V
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := pointAction ρ
  obtain ⟨e,_,he⟩ := FiniteField.card k 2
  have hp : 2 ∣ Nat.card V := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := k) (V := V),he]
    exact dvd_pow (dvd_pow_self 2 e.ne_zero) (Module.finrank_pos (R := k) (M := V)).ne'
  have hz : (0 : V) ∈ MulAction.fixedPoints G V := by
    intro g
    exact (ρ g).map_zero
  obtain ⟨v,hv,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hp hz
  exact ⟨v,Ne.symm hne,hv⟩

/-- The finite prime-field orbit span of one vector. -/
def orbitSpan [CharP k 2] (v : V) :
    letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
    Submodule (ZMod 2) V := by
  letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  exact Submodule.span (ZMod 2) (Set.range (fun g : G => ρ g v))

/-- Represented actions preserve the entire finite prime-field span. -/
theorem orbitSpan_stable [CharP k 2] (v : V) (g : G) {x : V} (hx : x ∈ orbitSpan ρ v) :
    ρ g x ∈ orbitSpan ρ v := by
  letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h,rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨g*h,by change ρ (g*h) v = ρ g (ρ h v); rw [map_mul]; rfl⟩
  | zero => rw [map_zero]; exact (orbitSpan ρ v).zero_mem
  | add y z _ _ hy hz => simpa only [map_add] using (orbitSpan ρ v).add_mem hy hz
  | smul c y _ hy =>
    change ρ g ((ZMod.castHom (dvd_refl 2) k c) • y) ∈ _
    rw [map_smul]
    exact (orbitSpan ρ v).smul_mem c hy

/-- Action restricted to its prime-field orbit span, with every value retained. -/
def orbitRepresentation [CharP k 2] (v : V) :
    letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
    G →* Module.End (ZMod 2) (orbitSpan ρ v) := by
  letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  exact {
  toFun g :=
    { toFun x := ⟨ρ g x.val,orbitSpan_stable ρ v g x.property⟩
      map_add' x y := Subtype.ext ((ρ g).map_add x.val y.val)
      map_smul' c x := Subtype.ext ((ρ g).map_smul ((ZMod.castHom (dvd_refl 2) k) c) x.val) }
  map_one' := by ext x; exact LinearMap.congr_fun (map_one ρ) x.val
  map_mul' g h := by ext x; exact LinearMap.congr_fun (map_mul ρ g h) x.val }

/-- Finite 2-groups have a nonzero fixed vector over ANY characteristic-two field,
without assuming the vector space finite-dimensional. -/
theorem finite_group_fixed [CharP k 2] [Finite G] [Nontrivial V]
    (hG : IsPGroup 2 G) : ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  letI : Module (ZMod 2) V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  have hm : v ∈ orbitSpan ρ v := by
    apply Submodule.subset_span
    exact ⟨1,by change ρ 1 v = v; rw [map_one]; rfl⟩
  letI : Module.Finite (ZMod 2) (orbitSpan ρ v) := Module.Finite.span_of_finite _ (Set.finite_range _)
  letI : Nontrivial (orbitSpan ρ v) := ⟨⟨⟨v,hm⟩,0,by intro he; exact hv (congrArg Subtype.val he)⟩⟩
  obtain ⟨w,hw,hfix⟩ := finite_field_fixed (orbitRepresentation ρ v) hG
  refine ⟨w.val,?_,?_⟩
  · intro h
    exact hw (Subtype.ext h)
  · intro g
    exact congrArg Subtype.val (hfix g)
end LocalDensityMass.TwoGroupFixedVectors
