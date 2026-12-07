import LocalDensityMass.Foundations.Unipotence.UnitriangularPreimageSeries
import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagDiagonal

/-! Ambient triangular conjugation on the whole kernel depth pullbacks.
Both arrays and kernel maps remain unchanged. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.TriangularPoints
variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n : ℕ}

/-- Upper triangular matrices are exactly the zero-shift input needed here. -/
theorem upper_shift {M : Matrix (Fin n) (Fin n) T} (hM : upper M) : Unitriangular.Shift 0 M := by
  intro i j h
  exact hM i j (by change j.val < i.val; omega)

/-- The whole conjugation difference keeps every coefficient depth. -/
theorem conjugate_shift (p x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T)
    (hp : upper p.matrix ∧ upper p.inverse) {s : ℕ}
    (hx : Unitriangular.Shift s (x.matrix-1)) :
    Unitriangular.Shift s ((p*x*p⁻¹).matrix-1) := by
  have he : (p*x*p⁻¹).matrix-1 = p.matrix*(x.matrix-1)*p.inverse := by
    change p.matrix*x.matrix*p.inverse-1 = _
    rw [mul_sub,sub_mul,Matrix.mul_one,p.mul_inverse]
  rw [he]
  simpa only [Nat.zero_add,Nat.add_zero] using
    Unitriangular.shift_mul (Unitriangular.shift_mul (upper_shift hp.1) hx) (upper_shift hp.2)

/-- At the first permitted height only the two diagonal endpoint factors survive. -/
theorem leading_product {P M Q : Matrix (Fin n) (Fin n) T}
    (hP : upper P) (hQ : upper Q) {s : ℕ} (hM : Unitriangular.Shift s M)
    (i j : Fin n) (hij : j.val=i.val+s) :
    (P*M*Q) i j = P i i * M i j * Q j j := by
  classical
  have hPM : Unitriangular.Shift s (P*M) := by
    simpa only [Nat.zero_add] using Unitriangular.shift_mul (upper_shift hP) hM
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · congr 1
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · intro t _ hti
      by_cases hlt : t < i
      · rw [hP i t hlt,zero_mul]
      · rw [hM t j (by have hi : i < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hti); change i.val < t.val at hi; omega),mul_zero]
    · simp
  · intro t _ htj
    by_cases hlt : t < j
    · rw [hPM i t (by change t.val<j.val at hlt; omega),zero_mul]
    · rw [hQ t j (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm htj)),mul_zero]
  · simp

/-- The first strict-upper entry transforms by its literal diagonal ratio. -/
theorem conjugate_leading (p x : NaiveOrthogonal.Point (0 : Matrix (Fin n) (Fin n) A) T)
    (hp : upper p.matrix ∧ upper p.inverse) {s : ℕ} (hs : 0<s)
    (hx : Unitriangular.Shift s (x.matrix-1)) (i j : Fin n) (hij : j.val=i.val+s) :
    (p*x*p⁻¹).matrix i j = p.matrix i i * x.matrix i j * p.inverse j j := by
  have he : (p*x*p⁻¹).matrix-1 = p.matrix*(x.matrix-1)*p.inverse := by
    change p.matrix*x.matrix*p.inverse-1 = _
    rw [mul_sub,sub_mul,Matrix.mul_one,p.mul_inverse]
  have h := congrArg (fun M => M i j) he
  rw [leading_product hp.1 hp.2 hx i j hij] at h
  have hne : i≠j := by intro h; subst j; omega
  simpa only [Matrix.sub_apply,Matrix.one_apply,ite_eq_right hne,sub_zero] using h
end LocalDensityMass.TriangularPoints

namespace LocalDensityMass.TriangularKernelDepth
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj D]
  (q : G ⟶ D) [IsMonHom q]
local instance depthKernelGroup : GrpObj (GroupSchemeKernel.object (k := k) q) := GroupSchemeKernel.groupObject (k := k) q
local instance depthKernelHom : IsMonHom (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_isMonHom (k := k) q
local instance depthKernelMono : Mono (GroupSchemeKernel.inclusion (k := k) q) := GroupSchemeKernel.inclusion_mono (k := k) q

/-- Whole kernel conjugation, with its regular lift. -/
def kernelConjugate {X : Over (NaiveOrthogonal.Base (A := k))} (g : X ⟶ G) (x : X ⟶ (GroupSchemeKernel.object (k := k) q)) : X ⟶ (GroupSchemeKernel.object (k := k) q) :=
  GroupSchemeKernel.lift (k := k) q (g*(x≫(GroupSchemeKernel.inclusion (k := k) q))*g⁻¹) (by
    rw [MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,
      GroupSchemeKernel.inclusion_identity,MonObj.comp_one,mul_one,mul_inv_cancel])

theorem kernelConjugate_triangle {X : Over (NaiveOrthogonal.Base (A := k))} (g : X ⟶ G) (x : X ⟶ (GroupSchemeKernel.object (k := k) q)) :
    kernelConjugate q g x ≫ (GroupSchemeKernel.inclusion (k := k) q) = g*(x≫(GroupSchemeKernel.inclusion (k := k) q))*g⁻¹ := GroupSchemeKernel.lift_inclusion _ _ _

variable {V : Type u} [AddCommGroup V] [Module k V] {n N : ℕ}
  (b : Basis (Fin n) k V) (c : Basis (Fin N) k V) (ρ : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (g : X ⟶ G),
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).matrix ∧
    TriangularPoints.upper (TriangularCharacters.arrays G b c ρ X g).inverse)
local instance depthUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N
variable (f : (GroupSchemeKernel.object (k := k) q) ⟶ Unitriangular.object k N) [IsMonHom f]
  (hf : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (x : X ⟶ (GroupSchemeKernel.object (k := k) q)),
    (Unitriangular.schemePointsMulEquiv k N X (x≫f)).val =
      TriangularCharacters.arrays G b c ρ X (x≫(GroupSchemeKernel.inclusion (k := k) q)))
local instance depthCoefficientGroup (d : ℕ) : GrpObj (Unitriangular.Depth.object k N d) :=
  Unitriangular.Depth.groupObject k N d
local instance depthCoefficientClosed (d : ℕ) : IsClosedImmersion (Unitriangular.Depth.inclusion k N d).left :=
  Unitriangular.Depth.inclusion_closed k N d
local instance depthCoefficientHom (d : ℕ) : IsMonHom (Unitriangular.Depth.inclusion k N d) :=
  Unitriangular.Depth.inclusion_isMonHom k N d
local instance depthCoefficientMono (d : ℕ) : Mono (Unitriangular.Depth.inclusion k N d) :=
  Over.mono_of_mono_left _
local instance depthPullbackGroup (d : ℕ) : GrpObj ((Unitriangular.Preimage.object (k := k) f d)) :=
  ClosedGroupPreimage.groupObject f (Unitriangular.Depth.inclusion k N d)
local instance depthPullbackMono (d : ℕ) : Mono ((Unitriangular.Preimage.inclusion (k := k) f d)) :=
  Over.mono_of_mono_left _
local instance depthPullbackHom (d : ℕ) : IsMonHom ((Unitriangular.Preimage.inclusion (k := k) f d)) :=
  ClosedGroupPreimage.fst_isMonHom f (Unitriangular.Depth.inclusion k N d)

/-- The literal depth inclusion into the ambient group is a genuine group map. -/
theorem stage_isMonHom (d : ℕ) : IsMonHom
    (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q) := by
  infer_instance

/-- Every whole depth stage is actually closed in the ambient group. -/
theorem stage_closed (d : ℕ) : IsClosedImmersion
    (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q).left := by
  let : IsClosedImmersion (GroupSchemeKernel.inclusion (k := k) q).left := GroupSchemeKernel.inclusion_closed q
  let : IsClosedImmersion (Unitriangular.Preimage.inclusion (k := k) f d).left :=
    ClosedGroupPreimage.fst_closed f (Unitriangular.Depth.inclusion k N d)
  change IsClosedImmersion ((Unitriangular.Preimage.inclusion (k := k) f d).left ≫
    (GroupSchemeKernel.inclusion (k := k) q).left)
  infer_instance

include ht hf in
/-- Ambient conjugation preserves the entire coefficient-depth stage. -/
theorem conjugate_depth (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ (Unitriangular.Preimage.object (k := k) f d)) :
    Unitriangular.Preimage.arrays (k := k) f X (kernelConjugate q g (x≫(Unitriangular.Preimage.inclusion (k := k) f d))) ∈ Unitriangular.depthSubgroup d := by
  have hx := Unitriangular.Preimage.inclusion_depth (k := k) f d x
  change Unitriangular.Shift (d+1)
    ((Unitriangular.schemePointsMulEquiv k N X ((x≫(Unitriangular.Preimage.inclusion (k := k) f d))≫f)).val.matrix-1) at hx
  rw [hf] at hx
  change Unitriangular.Shift (d+1)
    ((Unitriangular.schemePointsMulEquiv k N X (kernelConjugate q g (x≫(Unitriangular.Preimage.inclusion (k := k) f d))≫f)).val.matrix-1)
  rw [hf,kernelConjugate_triangle,map_mul,map_mul,map_inv]
  exact TriangularPoints.conjugate_shift _ _ (ht X g) hx

/-- The whole depth pullback supplies the unique regular conjugate. -/
def conjugateLift (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ (Unitriangular.Preimage.object (k := k) f d)) : X ⟶ (Unitriangular.Preimage.object (k := k) f d) :=
  Unitriangular.Preimage.lift (k := k) f d (kernelConjugate q g (x≫(Unitriangular.Preimage.inclusion (k := k) f d))) (conjugate_depth q b c ρ ht f hf d g x)

theorem conjugateLift_triangle (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ (Unitriangular.Preimage.object (k := k) f d)) :
    conjugateLift q b c ρ ht f hf d g x ≫ ((Unitriangular.Preimage.inclusion (k := k) f d)≫(GroupSchemeKernel.inclusion (k := k) q)) = g*(x≫((Unitriangular.Preimage.inclusion (k := k) f d)≫(GroupSchemeKernel.inclusion (k := k) q)))*g⁻¹ := by
  rw [← Category.assoc,conjugateLift,Unitriangular.Preimage.lift_inclusion,kernelConjugate_triangle,Category.assoc]

/-- This is a regular conjugation map, not a group homomorphism from the product. -/
def conjugation (d : ℕ) : G ⊗ (Unitriangular.Preimage.object (k := k) f d) ⟶ (Unitriangular.Preimage.object (k := k) f d) :=
  conjugateLift q b c ρ ht f hf d (fst _ _) (snd _ _)

theorem conjugation_triangle (d : ℕ) :
    conjugation q b c ρ ht f hf d ≫ ((Unitriangular.Preimage.inclusion (k := k) f d)≫(GroupSchemeKernel.inclusion (k := k) q)) =
      fst G ((Unitriangular.Preimage.object (k := k) f d)) * (snd G ((Unitriangular.Preimage.object (k := k) f d)) ≫ ((Unitriangular.Preimage.inclusion (k := k) f d)≫(GroupSchemeKernel.inclusion (k := k) q))) * (fst G ((Unitriangular.Preimage.object (k := k) f d)))⁻¹ :=
  conjugateLift_triangle q b c ρ ht f hf d _ _

/-- Every Scheme test of the regular map retains the conjugation word. -/
theorem conjugation_tests (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    lift g x ≫ conjugation q b c ρ ht f hf d = conjugateLift q b c ρ ht f hf d g x := by
  apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f d ≫
    GroupSchemeKernel.inclusion (k := k) q)).mp
  rw [Category.assoc,conjugation_triangle,conjugateLift_triangle]
  simp only [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,lift_fst,lift_snd]

/-- The whole conjugation satisfies the unit equation on every Scheme. -/
theorem conjugateLift_one (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    conjugateLift q b c ρ ht f hf d 1 x = x := by
  apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f d ≫
    GroupSchemeKernel.inclusion (k := k) q)).mp
  rw [conjugateLift_triangle,one_mul,inv_one,mul_one]

/-- The whole maps satisfy the product equation. No group-map claim is
made about conjugation from the product group. -/
theorem conjugateLift_mul (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g h : X ⟶ G) (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    conjugateLift q b c ρ ht f hf d (g*h) x =
      conjugateLift q b c ρ ht f hf d g (conjugateLift q b c ρ ht f hf d h x) := by
  apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f d ≫
    GroupSchemeKernel.inclusion (k := k) q)).mp
  simp only [conjugateLift_triangle,mul_inv_rev,mul_assoc]

/-- The regular conjugation map has its whole unit equation. -/
theorem conjugation_one (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    lift (1 : X ⟶ G) x ≫ conjugation q b c ρ ht f hf d = x := by
  rw [conjugation_tests,conjugateLift_one]

/-- The regular conjugation map has its whole product equation. -/
theorem conjugation_mul (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g h : X ⟶ G) (x : X ⟶ Unitriangular.Preimage.object (k := k) f d) :
    lift (g*h) x ≫ conjugation q b c ρ ht f hf d =
      lift g (lift h x ≫ conjugation q b c ρ ht f hf d) ≫ conjugation q b c ρ ht f hf d := by
  rw [conjugation_tests,conjugation_tests,conjugation_tests,conjugateLift_mul]

include ht hf in
/-- The depth stage is normal in the entire ambient group on every Scheme. -/
theorem ambient_normal (d : ℕ) (X : Over (NaiveOrthogonal.Base (A := k))) :
    (GroupSchemeKernel.pointHom
      (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q) X).range.Normal := by
  constructor
  intro x hx g
  obtain ⟨y,rfl⟩ := hx
  exact ⟨conjugateLift q b c ρ ht f hf d g y,conjugateLift_triangle q b c ρ ht f hf d g y⟩

/-- Each leading-height coordinate has the diagonal-ratio transformation
under the ambient conjugation, on every Scheme test. -/
theorem conjugateLift_leading (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ Unitriangular.Preimage.object (k := k) f d)
    (i j : Fin N) (hij : j.val=i.val+(d+1)) :
    (TriangularCharacters.arrays G b c ρ X
      (conjugateLift q b c ρ ht f hf d g x ≫
        (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q))).matrix i j =
      (TriangularCharacters.arrays G b c ρ X g).matrix i i *
      (TriangularCharacters.arrays G b c ρ X
        (x ≫ (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q))).matrix i j *
      (TriangularCharacters.arrays G b c ρ X g).inverse j j := by
  have hx := Unitriangular.Preimage.inclusion_depth (k := k) f d x
  change Unitriangular.Shift (d+1)
    ((Unitriangular.schemePointsMulEquiv k N X ((x≫Unitriangular.Preimage.inclusion (k := k) f d)≫f)).val.matrix-1) at hx
  rw [hf,Category.assoc] at hx
  rw [conjugateLift_triangle,map_mul,map_mul,map_inv]
  exact TriangularPoints.conjugate_leading _ _ (ht X g) (by omega) hx i j hij

/-- The regular map retains the literal leading-height equation on every Scheme. -/
theorem conjugation_leading (d : ℕ) {X : Over (NaiveOrthogonal.Base (A := k))}
    (g : X ⟶ G) (x : X ⟶ Unitriangular.Preimage.object (k := k) f d)
    (i j : Fin N) (hij : j.val=i.val+(d+1)) :
    (TriangularCharacters.arrays G b c ρ X
      ((lift g x ≫ conjugation q b c ρ ht f hf d) ≫
        (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q))).matrix i j =
      (TriangularCharacters.arrays G b c ρ X g).matrix i i *
      (TriangularCharacters.arrays G b c ρ X
        (x ≫ (Unitriangular.Preimage.inclusion (k := k) f d ≫ GroupSchemeKernel.inclusion (k := k) q))).matrix i j *
      (TriangularCharacters.arrays G b c ρ X g).inverse j j := by
  rw [conjugation_tests]
  exact conjugateLift_leading q b c ρ ht f hf d g x i j hij

/-- A faithful UT factor kills the whole terminal depth stage,
including dimension zero. No field-point comparison is used. -/
theorem terminal_tests [Mono f] (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ Unitriangular.Preimage.object (k := k) f N) : x=1 := by
  apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f N)).mp
  apply (cancel_mono f).mp
  simp only [Category.assoc,Unitriangular.Preimage.terminal_identity,MonObj.comp_one,MonObj.one_comp]

/-- The first depth stage retains the entire kernel on every
Scheme, with unique whole lifts and no point-surjectivity inference. -/
theorem initial_lifts (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ GroupSchemeKernel.object (k := k) q) :
    ∃! y : X ⟶ Unitriangular.Preimage.object (k := k) f 0,
      y ≫ Unitriangular.Preimage.inclusion (k := k) f 0 = x := by
  refine ⟨x ≫ Unitriangular.Preimage.initialLift f,?_,?_⟩
  · change (x ≫ Unitriangular.Preimage.initialLift f) ≫ Unitriangular.Preimage.inclusion f 0 = x
    rw [Category.assoc,Unitriangular.Preimage.initialLift_triangle,Category.comp_id]
  · intro z hz
    apply (cancel_mono (Unitriangular.Preimage.inclusion (k := k) f 0)).mp
    rw [hz,Category.assoc,Unitriangular.Preimage.initialLift_triangle,Category.comp_id]
end LocalDensityMass.TriangularKernelDepth
