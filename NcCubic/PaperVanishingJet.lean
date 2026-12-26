/- First-order points of normalized affine charts. The differential
of the quotient x ↦ x / xₐ kills the radial direction. -/
module

public import NcCubic.PaperVanishingDirection
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial TrivSqZeroExt
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} {Z : Variety r n}

abbrev Jet := TrivSqZeroExt ℂ ℂ
def pair (u v : ℂ) : Jet := (u,v)
@[simp] theorem fst_pair (u v : ℂ) : (pair u v).fst = u := rfl
@[simp] theorem snd_pair (u v : ℂ) : (pair u v).snd = v := rfl

def jetPoly (x v : Vec r) : S r →+* Jet where
  toFun f := pair (eval x f) (eval x (D v f))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by
    ext
    · simp
    · simp [Derivation.leibniz,mul_comm]

@[simp] theorem jetPoly_C (x v : Vec r) (c : ℂ) : jetPoly x v (C c) = inl c := by
  ext <;> simp [jetPoly]

@[simp] theorem jetPoly_X (x v : Vec r) (j : Idx r) :
    jetPoly x v (X j) = pair (x j) (v j) := by
  ext <;> simp [jetPoly]

variable (x : Z.Point) (a : Idx r)

def normal (ha : x.coord a ≠ 0) := scale x (x.coord a)⁻¹ (inv_ne_zero ha)

def dn (v : Vec r) := (x.coord a)⁻¹ • v -
  (v a * ((x.coord a)⁻¹)^2) • x.coord

theorem normal_a (ha : x.coord a ≠ 0) : (normal x a ha).coord a = 1 :=
  inv_mul_cancel₀ ha

theorem dn_a (ha : x.coord a ≠ 0) (v : Vec r) : dn x a v a = 0 := by
  simp [dn]
  field_simp
  ring

theorem dn_radial (ha : x.coord a ≠ 0) : dn x a x.coord = 0 := by
  ext j
  simp [dn]
  field_simp
  ring

theorem dn_tangent (ha : x.coord a ≠ 0) {v : Vec r} (hv : v ∈ tangent x) :
    dn x a v ∈ tangent (normal x a ha) := by
  rw [normal,scale_tangent]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv)
    (Submodule.smul_mem _ _ (radial x))

theorem jetPoly_tangent {v : Vec r} (hv : v ∈ tangent x) :
    Z.ideal.toIdeal ≤ RingHom.ker (jetPoly x.coord v) := by
  intro f hf
  rw [RingHom.mem_ker]
  apply TrivSqZeroExt.ext
  · exact x.vanish hf
  · exact D_tangent x hv f (fun y => y.vanish hf)

theorem jetPoly_slice (ha : x.coord a ≠ 0) {v : Vec r} (hv : v ∈ tangent x) :
    ResidualZero.slice Z.ideal a ≤
      RingHom.ker (jetPoly (normal x a ha).coord (dn x a v)) := by
  rw [ResidualZero.slice,sup_le_iff,Ideal.span_singleton_le_iff_mem,
    RingHom.mem_ker,map_sub,map_one,jetPoly_X,normal_a,dn_a x a ha,sub_eq_zero]
  exact ⟨jetPoly_tangent _ (dn_tangent _ _ _ hv),rfl⟩

theorem jetPoly_normal (ha : x.coord a ≠ 0) (v : Vec r) (j : Idx r) :
    jetPoly (normal x a ha).coord (dn x a v) (X j) =
      pair (x.coord j) (v j) * (pair (x.coord a) (v a))⁻¹ := by
  rw [jetPoly_X]
  ext
  · simp [normal,scale,Point.coord,mul_comm]
  · simp [dn]
    ring

end NcCubic.Paper.LowTwist.Variety
