import Mathlib.RingTheory.TensorProduct.Maps

/-! The FOUR whole tensor faces,flip and both unit maps of a coordinate cocycle, with complete algebra-map naturality. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorAdditiveCocycle
universe u
variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]
abbrev Square (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] := R ⊗[k] R
abbrev Cube (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] := (R ⊗[k] R) ⊗[k] R

def yz : Square k R →ₐ[k] Cube k R :=
  Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
    Algebra.TensorProduct.includeRight

def addZ (δ : R →ₐ[k] Square k R) : Square k R →ₐ[k] Cube k R :=
  Algebra.TensorProduct.map δ (AlgHom.id k R)

def xAdd (δ : R →ₐ[k] Square k R) : Square k R →ₐ[k] Cube k R :=
  (Algebra.TensorProduct.assoc k k k R R R).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k R) δ)

def xy : Square k R →ₐ[k] Cube k R := Algebra.TensorProduct.includeLeft

def defect (δ : R →ₐ[k] Square k R) (z : Square k R) : Cube k R :=
  yz z - addZ δ z + xAdd δ z - xy z

def flip : Square k R →ₐ[k] Square k R := (Algebra.TensorProduct.comm k R R).toAlgHom

def leftUnit (ε : R →ₐ[k] k) : Square k R →ₐ[k] R :=
  Algebra.TensorProduct.productMap ((Algebra.ofId k R).comp ε) (AlgHom.id k R)

def rightUnit (ε : R →ₐ[k] k) : Square k R →ₐ[k] R :=
  Algebra.TensorProduct.productMap (AlgHom.id k R) ((Algebra.ofId k R).comp ε)

def Normalized (δ : R →ₐ[k] Square k R) (ε : R →ₐ[k] k) (z : Square k R) : Prop :=
  defect δ z = 0 ∧ flip z = z ∧ leftUnit ε z = 0 ∧ rightUnit ε z = 0

def squareMap (e : R →ₐ[k] S) : Square k R →ₐ[k] Square k S := Algebra.TensorProduct.map e e

def cubeMap (e : R →ₐ[k] S) : Cube k R →ₐ[k] Cube k S := Algebra.TensorProduct.map (squareMap e) e

theorem yz_natural (e : R →ₐ[k] S) (z : Square k R) : cubeMap e (yz z) = yz (squareMap e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b => simp [cubeMap,squareMap,yz,Algebra.TensorProduct.productMap_apply_tmul]

theorem xy_natural (e : R →ₐ[k] S) (z : Square k R) : cubeMap e (xy z) = xy (squareMap e z) := by
  simp [cubeMap,xy,Algebra.TensorProduct.map_tmul]

theorem addZ_natural (e : R →ₐ[k] S) (δR : R →ₐ[k] Square k R) (δS : S →ₐ[k] Square k S)
    (hδ : (squareMap e).comp δR = δS.comp e) (z : Square k R) :
    cubeMap e (addZ δR z) = addZ δS (squareMap e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b =>
    have h := AlgHom.congr_fun hδ a
    simpa [cubeMap,squareMap,addZ,Algebra.TensorProduct.map_tmul] using
      congrArg (fun t : Square k S => t ⊗ₜ[k] e b) h

theorem xAdd_natural (e : R →ₐ[k] S) (δR : R →ₐ[k] Square k R) (δS : S →ₐ[k] Square k S)
    (hδ : (squareMap e).comp δR = δS.comp e) (z : Square k R) :
    cubeMap e (xAdd δR z) = xAdd δS (squareMap e z) := by
  have ha (a : R) (t : Square k R) :
      cubeMap e ((Algebra.TensorProduct.assoc k k k R R R).symm (a ⊗ₜ[k] t)) =
      (Algebra.TensorProduct.assoc k k k S S S).symm (e a ⊗ₜ[k] squareMap e t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t v ht hv => simp only [TensorProduct.tmul_add,map_add,ht,hv]
    | tmul b c => simp [cubeMap,squareMap]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b =>
    have h := AlgHom.congr_fun hδ b
    simpa [xAdd,squareMap,Algebra.TensorProduct.map_tmul,ha] using
      congrArg (fun t : Square k S =>
        (Algebra.TensorProduct.assoc k k k S S S).symm (e a ⊗ₜ[k] t)) h

theorem defect_natural (e : R →ₐ[k] S) (δR : R →ₐ[k] Square k R) (δS : S →ₐ[k] Square k S)
    (hδ : (squareMap e).comp δR = δS.comp e) (z : Square k R) :
    cubeMap e (defect δR z) = defect δS (squareMap e z) := by
  simp only [defect,map_sub,map_add,yz_natural,xy_natural,addZ_natural e δR δS hδ,xAdd_natural e δR δS hδ]

theorem flip_natural (e : R →ₐ[k] S) (z : Square k R) :
    squareMap e (flip z) = flip (squareMap e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b => simp [squareMap,flip]

theorem leftUnit_natural (e : R →ₐ[k] S) (εR : R →ₐ[k] k) (εS : S →ₐ[k] k)
    (hε : εR = εS.comp e) (z : Square k R) :
    e (leftUnit εR z) = leftUnit εS (squareMap e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b => simp [leftUnit,squareMap,hε,Algebra.TensorProduct.productMap_apply_tmul]

theorem rightUnit_natural (e : R →ₐ[k] S) (εR : R →ₐ[k] k) (εS : S →ₐ[k] k)
    (hε : εR = εS.comp e) (z : Square k R) :
    e (rightUnit εR z) = rightUnit εS (squareMap e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b => simp [rightUnit,squareMap,hε,Algebra.TensorProduct.productMap_apply_tmul]

theorem squareMap_inverse (e : R ≃ₐ[k] S) :
    (squareMap e.symm.toAlgHom).comp (squareMap e.toAlgHom) = AlgHom.id k (Square k R) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [AlgHom.comp_apply,map_add,hz,hw]
  | tmul a b => simp [squareMap]

theorem cubeMap_inverse (e : R ≃ₐ[k] S) :
    (cubeMap e.symm.toAlgHom).comp (cubeMap e.toAlgHom) = AlgHom.id k (Cube k R) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [AlgHom.comp_apply,map_add,hz,hw]
  | tmul a b =>
    change squareMap e.symm.toAlgHom (squareMap e.toAlgHom a) ⊗ₜ[k] e.symm (e b) = a ⊗ₜ[k] b
    have he := AlgHom.congr_fun (squareMap_inverse e) a
    simpa only [AlgHom.comp_apply,AlgHom.id_apply,AlgEquiv.symm_apply_apply] using
      congrArg (fun t => t ⊗ₜ[k] b) he

theorem squareMap_injective (e : R ≃ₐ[k] S) : Function.Injective (squareMap e.toAlgHom) := by
  intro z w h
  have he := congrArg (squareMap e.symm.toAlgHom) h
  change ((squareMap e.symm.toAlgHom).comp (squareMap e.toAlgHom)) z =
    ((squareMap e.symm.toAlgHom).comp (squareMap e.toAlgHom)) w at he
  simpa only [squareMap_inverse,AlgHom.id_apply] using he

theorem cubeMap_injective (e : R ≃ₐ[k] S) : Function.Injective (cubeMap e.toAlgHom) := by
  intro z w h
  have he := congrArg (cubeMap e.symm.toAlgHom) h
  change ((cubeMap e.symm.toAlgHom).comp (cubeMap e.toAlgHom)) z =
    ((cubeMap e.symm.toAlgHom).comp (cubeMap e.toAlgHom)) w at he
  simpa only [cubeMap_inverse,AlgHom.id_apply] using he

/-- Whole normalized symmetric cocycle reflection through both inverse maps. -/
theorem normalized_equiv (e : R ≃ₐ[k] S) (δR : R →ₐ[k] Square k R) (δS : S →ₐ[k] Square k S)
    (εR : R →ₐ[k] k) (εS : S →ₐ[k] k)
    (hδ : (squareMap e.toAlgHom).comp δR = δS.comp e.toAlgHom) (hε : εR = εS.comp e.toAlgHom)
    (z : Square k R) : Normalized δR εR z ↔ Normalized δS εS (squareMap e.toAlgHom z) := by
  have hz {a : Cube k R} : cubeMap e.toAlgHom a = 0 ↔ a = 0 := by
    constructor
    · intro h;apply cubeMap_injective e;simpa using h
    · intro h;rw [h,map_zero]
  have hs {a b : Square k R} : squareMap e.toAlgHom a = squareMap e.toAlgHom b ↔ a = b :=
    ⟨fun h => squareMap_injective e h,fun h => congrArg _ h⟩
  have hu {a : R} : e.toAlgHom a = 0 ↔ a = 0 := by
    constructor
    · intro h;apply e.injective;simpa using h
    · intro h;rw [h,map_zero]
  simp only [Normalized,← defect_natural e.toAlgHom δR δS hδ,
    ← flip_natural,← leftUnit_natural e.toAlgHom εR εS hε,
    ← rightUnit_natural e.toAlgHom εR εS hε,hz,hs,hu]
end LocalDensityMass.TensorAdditiveCocycle
