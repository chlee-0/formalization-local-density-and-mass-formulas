import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Spectrum.Prime.Defs

/-! Primitive projective vector classes modulo UNITS over an arbitrary ring.
This is the globally trivialized line part,not the full projective scheme
functor. Zero/nonreduced receivers and empty coordinate types are retained. -/
noncomputable section
open scoped Matrix BigOperators
universe u
namespace LocalDensityMass.PrimitiveProjective
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- A split free line generator, with a coordinate functional. -/
def Primitive (v : Fin n → R) : Prop := ∃ w : Fin n → R,dotProduct w v = 1
abbrev Vector (R : Type u) [CommRing R] (n : ℕ) := {v : Fin n → R // Primitive v}

/-- Inverse matrices preserve primitivity over every ring. -/
theorem primitive_mulVec (M N : Matrix (Fin n) (Fin n) R) (hNM : N*M=1)
    {v : Fin n → R} (hv : Primitive v) : Primitive (M.mulVec v) := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨Matrix.vecMul w N,?_⟩
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec]
  exact hw

/-- A scalar relating two primitive generators is automatically a unit. -/
theorem scalar_isUnit {v w : Fin n → R} (hv : Primitive v) (c : R) (hc : v = c • w) : IsUnit c := by
  obtain ⟨a,ha⟩ := hv
  rw [hc,dotProduct_smul,smul_eq_mul] at ha
  exact isUnit_iff_exists_inv.mpr ⟨dotProduct a w,ha⟩

/-- The scalar of a primitive generator is unique over every receiver. -/
theorem scalar_unique {v : Fin n → R} (hv : Primitive v) (c d : R) (h : c • v = d • v) : c=d := by
  obtain ⟨w,hw⟩ := hv
  have he := congrArg (dotProduct w) h
  simpa only [dotProduct_smul,hw,smul_eq_mul,mul_one] using he

/-- Nonzero field vectors are primitive;no such implication is used for rings. -/
theorem primitive_of_ne_zero {k : Type u} [Field k] {v : Fin n → k} (hv : v ≠ 0) : Primitive v := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact not_not.mp (fun hi => h ⟨i,hi⟩)
  refine ⟨Pi.single i ((v i)⁻¹),?_⟩
  simp [dotProduct,Pi.single_apply,inv_mul_cancel₀ hi]

/-- Every ring map preserves the primitive equation,including maps to0. -/
theorem primitive_map (f : R →+* S) {v : Fin n → R} (hv : Primitive v) : Primitive (f ∘ v) := by
  obtain ⟨w,hw⟩ := hv
  refine ⟨f ∘ w,?_⟩
  simpa only [dotProduct,Function.comp_apply,map_sum,map_mul,map_one] using congrArg f hw


/-- The coordinate ideal is the unit ideal,including the zero ring. -/
theorem coordinates_span_eq_top {v : Fin n → R} (hv : Primitive v) :
    Ideal.span (Set.range v) = ⊤ := by
  obtain ⟨w,hw⟩ := hv
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hw]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ (w i)
    (Ideal.subset_span ⟨i,rfl⟩))

/-- Every prime lies in at least one coordinate principal open. -/
theorem exists_coordinate_not_mem {v : Fin n → R} (hv : Primitive v)
    (p : PrimeSpectrum R) : ∃ i,v i ∉ p.asIdeal := by
  by_contra h
  have he : Ideal.span (Set.range v) ≤ p.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact not_not.mp (fun hi => h ⟨i,hi⟩)
  rw [coordinates_span_eq_top hv] at he
  exact p.isPrime.ne_top (top_le_iff.mp he)

/-- Unit proportionality is the exact relation on primitive vectors. -/
def vectorSetoid (R : Type u) [CommRing R] (n : ℕ) : Setoid (Vector R n) where
  r v w := ∃ a : Rˣ,v.val = (a : R) • w.val
  iseqv := ⟨fun v => ⟨1,by simp⟩,by
    rintro v w ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    rw [ha,smul_smul]
    simp,by
    rintro v w z ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    rw [ha,hb,smul_smul]
    rfl⟩

/-- Classes of globally trivialized primitive lines,with no representability claim. -/
def Class (R : Type u) [CommRing R] (n : ℕ) := Quotient (vectorSetoid R n)

def point (v : Fin n → R) (hv : Primitive v) : Class R n := Quotient.mk _ ⟨v,hv⟩

theorem point_eq_iff {v w : Fin n → R} (hv : Primitive v) (hw : Primitive w) :
    point v hv = point w hw ↔ ∃ a : Rˣ,v = (a : R) • w := Quotient.eq

/-- Arbitrary scalar proportionality equals unit proportionality only because both are primitive. -/
theorem point_eq_iff_scalar {v w : Fin n → R} (hv : Primitive v) (hw : Primitive w) :
    point v hv = point w hw ↔ ∃ c : R,v = c • w := by
  rw [point_eq_iff]
  constructor
  · rintro ⟨a,ha⟩;exact ⟨a,ha⟩
  · rintro ⟨c,hc⟩
    obtain ⟨a,ha⟩ := scalar_isUnit hv c hc
    exact ⟨a,by simpa only [ha] using hc⟩

/-- Scalar change of a primitive vector,retaining its coordinates. -/
def mapVector (f : R →+* S) (v : Vector R n) : Vector S n := ⟨f ∘ v.val,primitive_map f v.property⟩

def map (f : R →+* S) : Class R n → Class S n := Quotient.map (mapVector f) (by
  rintro v w ⟨a,ha⟩
  refine ⟨Units.map f.toMonoidHom a,?_⟩
  funext i
  change f (v.val i) = f (a : R) * f (w.val i)
  rw [ha]
  exact map_mul f _ _)

theorem map_point (f : R →+* S) (v : Fin n → R) (hv : Primitive v) :
    map f (point v hv) = point (f ∘ v) (primitive_map f hv) := rfl

theorem map_id (x : Class R n) : map (RingHom.id R) x = x := by
  induction x using Quotient.inductionOn with
  | _ v => rfl

theorem map_comp (f : R →+* S) (g : S →+* T) (x : Class R n) :
    map (g.comp f) x = map g (map f x) := by
  induction x using Quotient.inductionOn with
  | _ v => rfl

/-- Invertible matrices act on primitive generators using their honest inverses. -/
def actVector (A : (Matrix (Fin n) (Fin n) R)ˣ) (v : Vector R n) : Vector R n :=
  ⟨A.val.mulVec v.val,primitive_mulVec A.val A.inv A.inv_val v.property⟩

def act (A : (Matrix (Fin n) (Fin n) R)ˣ) : Class R n → Class R n :=
  Quotient.map (actVector A) (by
    rintro v w ⟨a,ha⟩
    refine ⟨a,?_⟩
    change A.val.mulVec v.val = (a : R) • A.val.mulVec w.val
    rw [ha,Matrix.mulVec_smul])

theorem act_point (A : (Matrix (Fin n) (Fin n) R)ˣ) (v : Fin n → R) (hv : Primitive v) :
    act A (point v hv) = point (A.val.mulVec v) (primitive_mulVec A.val A.inv A.inv_val hv) := rfl

theorem act_one (x : Class R n) : act 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact Matrix.one_mulVec _

theorem act_mul (A B : (Matrix (Fin n) (Fin n) R)ˣ) (x : Class R n) :
    act (A*B) x = act A (act B x) := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change (A.val * B.val).mulVec v.val = A.val.mulVec (B.val.mulVec v.val)
    rw [Matrix.mulVec_mulVec]

/-- Every scalar map retains the represented matrix action. -/
theorem map_act (f : R →+* S) (A : (Matrix (Fin n) (Fin n) R)ˣ) (x : Class R n) :
    map f (act A x) = act (Units.map (f.mapMatrix).toMonoidHom A) (map f x) := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext i
    simp [actVector,mapVector,Matrix.mulVec,dotProduct,map_sum,map_mul]
end LocalDensityMass.PrimitiveProjective
