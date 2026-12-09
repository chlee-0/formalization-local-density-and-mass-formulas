import LocalDensityMass.Geometry.Smoothening.AugmentedSmoothLocalDomain
import LocalDensityMass.Geometry.Smoothening.GenericIdentitySmoothness

/-! Smooth algebras over fields are reduced. Rational-point
local domains come from constructed conormal/adic coordinates; maximal-point
localization detects nilpotents. Faithful field extension removes the
algebraically closed hypothesis, without a reducedness certificate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SmoothFieldReduced
open IsLocalRing AffineEtaleReduction
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

/-- The local ring at a rational smooth point is a derived domain.
Prime localization is not asserted finitely presented or globally Smooth. -/
theorem rationalPoint_domain (ε : R →ₐ[K] K) [Algebra.Smooth K R] :
    IsDomain (RationalIdentity.PointRing ε) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  letI := RationalIdentity.point_formallySmooth ε
  exact AugmentedSmoothLocalDomain.domain (RationalIdentity.localCounit ε)

/-- Over an algebraically closed field every maximal point is rational; point-local domains detect all nilpotents, including empty spectra. -/
theorem reduced_of_isAlgClosed [IsAlgClosed K] [Algebra.Smooth K R] : IsReduced R := by
  constructor
  intro r hn
  by_contra hr
  let I : Ideal R := {
    carrier := {a | a * r = 0}
    zero_mem' := zero_mul r
    add_mem' := by
      intro a b ha hb
      change (a + b) * r = 0
      rw [add_mul, ha, hb, zero_add]
    smul_mem' := by
      intro a b hb
      change (a * b) * r = 0
      rw [mul_assoc, hb, mul_zero] }
  have hI : I ≠ ⊤ := by
    intro h
    apply hr
    have h1 : (1 : R) ∈ I := by rw [h]; trivial
    exact (one_mul r).symm.trans h1
  obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I hI
  letI : m.IsMaximal := hm
  let E := R ⧸ m
  letI : Field E := Ideal.Quotient.field m
  letI : Module.Finite K E := finite_of_finite_type_of_isJacobsonRing K E
  let τ : E →ₐ[K] K := IsAlgClosed.lift
  let ε : R →ₐ[K] K := τ.comp (Ideal.Quotient.mkₐ K m)
  have hk : RationalIdentity.pointIdeal ε = m := by
    ext x
    change τ (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
    change τ.toRingHom (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
    rw [map_eq_zero_iff _ τ.injective, Ideal.Quotient.eq_zero_iff_mem]
  let T := RationalIdentity.PointRing ε
  letI : IsDomain T := rationalPoint_domain ε
  have hz : algebraMap R T r = 0 := by
    apply IsNilpotent.eq_zero
    obtain ⟨n, hn⟩ := hn
    exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
  obtain ⟨s, hs⟩ :=
    (IsLocalization.map_eq_zero_iff (RationalIdentity.pointIdeal ε).primeCompl T r).mp hz
  apply s.property
  exact (congrArg (fun J : Ideal R => (s : R) ∈ J) hk).mpr (him hs)

/-- Scalar extension is injective, so geometric reducedness reflects
from the derived smooth algebra over the algebraic closure. -/
theorem reduced [Algebra.Smooth K R] : IsReduced R := by
  let L := AlgebraicClosure K
  let T := L ⊗[K] R
  letI : Algebra.Smooth L T := inferInstance
  letI : IsReduced T := reduced_of_isAlgClosed (K := L) (R := T)
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[K] T) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  constructor
  intro r hn
  apply hi
  rw [map_zero]
  apply IsNilpotent.eq_zero
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, by rw [← map_pow, hn, map_zero]⟩

end LocalDensityMass.SmoothFieldReduced
