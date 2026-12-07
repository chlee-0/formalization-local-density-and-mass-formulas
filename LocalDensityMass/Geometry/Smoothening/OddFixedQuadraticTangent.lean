import LocalDensityMass.Geometry.Smoothening.QuadraticDualNumberTangent
import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizerGroup

/-! Identity fibres of the same fixed-vector quotient. Every quadratic derivative, the exact fixed-vector equation and both inverses remain. -/
noncomputable section
open Matrix Module TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k V B : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Module.Free k V] [CommRing B] [Algebra k B]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Matrix evaluation at the scalar-extended vector. -/
def fixedVectorDerivative : Matrix (Fin r) (Fin r) B →ₗ[B] B ⊗[k] V where
  toFun N := Matrix.toLin (b.baseChange B) (b.baseChange B) N (1 ⊗ₜ[k] r₀)
  map_add' N P := by rw [map_add,LinearMap.add_apply]
  map_smul' c N := by rw [map_smul,LinearMap.smul_apply]; rfl

/-- Whole quadratic derivative AND N(r0)=0, with ideal entries. -/
def fixedSquareZeroTangent (I : Ideal B) : Submodule B (Matrix (Fin r) (Fin r) B) :=
  squareZeroIdentityTangentSubmodule b Q I ⊓ LinearMap.ker (fixedVectorDerivative b r₀)

/-- Fixed quadratic point: both inverse matrices are the 1+N/1-N. -/
def fixedSquareZeroIdentityPoint (I : Ideal B) (hI : I^2=⊥)
    (N : fixedSquareZeroTangent b Q r₀ I) : fixedPointGroup b Q r₀ B := by
  let z : pointGroup b Q B := squareZeroIdentityPoint b Q I hI ⟨N.val,N.property.1⟩
  refine ⟨z,?_⟩
  change Matrix.toLin (b.baseChange B) (b.baseChange B) (1+N.val) (1 ⊗ₜ[k] r₀) = _
  rw [map_add,LinearMap.add_apply,Matrix.toLin_one,LinearMap.id_apply]
  have h : Matrix.toLin (b.baseChange B) (b.baseChange B) N.val (1 ⊗ₜ[k] r₀)=0 := N.property.2
  rw [h,add_zero]

theorem fixedSquareZeroIdentityPoint_matrix (I : Ideal B) (hI : I^2=⊥)
    (N : fixedSquareZeroTangent b Q r₀ I) :
    (fixedSquareZeroIdentityPoint b Q r₀ I hI N).val.val.matrix = 1+N.val := rfl

theorem fixedSquareZeroIdentityPoint_inverse (I : Ideal B) (hI : I^2=⊥)
    (N : fixedSquareZeroTangent b Q r₀ I) :
    (fixedSquareZeroIdentityPoint b Q r₀ I hI N).val.val.inverse = 1-N.val := rfl

theorem fixedSquareZeroIdentityPoint_reduction (I : Ideal B) (hI : I^2=⊥)
    (N : fixedSquareZeroTangent b Q r₀ I) :
    (fixedSquareZeroIdentityPoint b Q r₀ I hI N).val.val.matrix.map (Ideal.Quotient.mk I)=1 :=
  squareZeroIdentityPoint_reduction b Q I hI ⟨N.val,N.property.1⟩

def FixedIdentityReductionPoint (I : Ideal B) :=
  {g : fixedPointGroup b Q r₀ B // g.val.val.matrix.map (Ideal.Quotient.mk I)=1}

/-- Recover the exact fixed-vector derivative, not merely off-diagonal equations. -/
def fixedSquareZeroIdentityVector (I : Ideal B) (hI : I^2=⊥)
    (g : FixedIdentityReductionPoint b Q r₀ I) : fixedSquareZeroTangent b Q r₀ I := by
  let f : IdentityReductionPoint b Q I := ⟨g.val.val,g.property⟩
  let N := squareZeroIdentityVector b Q I hI f
  refine ⟨N.val,N.property,?_⟩
  change Matrix.toLin (b.baseChange B) (b.baseChange B)
    (g.val.val.val.matrix-1) (1 ⊗ₜ[k] r₀)=0
  rw [map_sub,LinearMap.sub_apply,Matrix.toLin_one,LinearMap.id_apply]
  have h : Matrix.toLin (b.baseChange B) (b.baseChange B)
    g.val.val.val.matrix (1 ⊗ₜ[k] r₀)=1 ⊗ₜ[k] r₀ := g.val.property
  rw [h,sub_self]

/-- Both inverse functions between fixed identity points and full constrained tangents. -/
def fixedSquareZeroIdentityEquiv (I : Ideal B) (hI : I^2=⊥) :
    fixedSquareZeroTangent b Q r₀ I ≃ FixedIdentityReductionPoint b Q r₀ I where
  toFun N := ⟨fixedSquareZeroIdentityPoint b Q r₀ I hI N,
    fixedSquareZeroIdentityPoint_reduction b Q r₀ I hI N⟩
  invFun := fixedSquareZeroIdentityVector b Q r₀ I hI
  left_inv N := by
    apply Subtype.ext
    change 1+N.val-1=N.val
    abel
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : IdentityReductionPoint b Q I => z.val)
      ((squareZeroIdentityEquiv b Q I hI).apply_symm_apply ⟨g.val.val,g.property⟩)

/-- Same fixed quotient represents the constrained whole identity fibre. -/
def fixedSquareZeroIdentityCoordinateEquiv (I : Ideal B) (hI : I^2=⊥) :
    fixedSquareZeroTangent b Q r₀ I ≃
      {f : FixedRadicalRing b Q r₀ →ₐ[k] B //
        (fixedRepresented b Q r₀ f).val.val.matrix.map (Ideal.Quotient.mk I)=1} :=
  (fixedSquareZeroIdentityEquiv b Q r₀ I hI).trans
    { toFun := fun g => ⟨(fixedRepresented b Q r₀).symm g.val,by
        simpa only [Equiv.apply_symm_apply] using g.property⟩
      invFun := fun f => ⟨fixedRepresented b Q r₀ f.val,f.property⟩
      left_inv := fun g => by apply Subtype.ext; exact (fixedRepresented b Q r₀).apply_symm_apply g.val
      right_inv := fun f => by apply Subtype.ext; exact (fixedRepresented b Q r₀).symm_apply_apply f.val }

/-- Entire fixed quotient counit equality, without any square-zero premise. -/
theorem fixedIdentityReduction_iff_counit (I : Ideal B) (f : FixedRadicalRing b Q r₀ →ₐ[k] B) :
    (fixedRepresented b Q r₀ f).val.val.matrix.map (Ideal.Quotient.mk I)=1 ↔
      (Ideal.Quotient.mkₐ k I).comp f =
        (Ideal.Quotient.mkₐ k I).comp (fixedIdentityCoordinateMap b Q r₀) := by
  let q := fixedQuotient b Q r₀
  have hbase (x : Ring b Q) :
      fixedIdentityCoordinateMap (T := B) b Q r₀ (q x)=identityCoordinateMap b Q x :=
    AlgHom.congr_fun (fixedIdentityCoordinateMap_comp b Q r₀) x
  constructor
  · intro h
    have hf := (identityReduction_iff_counit b Q I (f.comp q)).mp h
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx := AlgHom.congr_fun hf x
    change Ideal.Quotient.mk I (f (q x))=Ideal.Quotient.mk I (identityCoordinateMap b Q x) at hx
    rw [← hbase x] at hx
    exact hx
  · intro h
    have hf : (Ideal.Quotient.mkₐ k I).comp (f.comp q) =
        (Ideal.Quotient.mkₐ k I).comp (identityCoordinateMap b Q) := by
      apply AlgHom.ext
      intro x
      have hx := AlgHom.congr_fun h (q x)
      change Ideal.Quotient.mk I (f (q x))=
        Ideal.Quotient.mk I (fixedIdentityCoordinateMap b Q r₀ (q x)) at hx
      rw [hbase x] at hx
      exact hx
    exact (identityReduction_iff_counit b Q I (f.comp q)).mpr hf

/-- Both directions of the constrained tangent/whole fixed-counit algebra-map equivalence. -/
def fixedSquareZeroIdentityCounitEquiv (I : Ideal B) (hI : I^2=⊥) :
    fixedSquareZeroTangent b Q r₀ I ≃
      {f : FixedRadicalRing b Q r₀ →ₐ[k] B //
        (Ideal.Quotient.mkₐ k I).comp f =
          (Ideal.Quotient.mkₐ k I).comp (fixedIdentityCoordinateMap b Q r₀)} :=
  (fixedSquareZeroIdentityCoordinateEquiv b Q r₀ I hI).trans
    { toFun := fun f => ⟨f.val,(fixedIdentityReduction_iff_counit b Q r₀ I f.val).mp f.property⟩
      invFun := fun f => ⟨f.val,(fixedIdentityReduction_iff_counit b Q r₀ I f.val).mpr f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end LocalDensityMass.QuadraticOrthogonal
