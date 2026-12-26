/- The only infinitesimal coordinate changes preserving the cubic
line are scalars. Uniqueness of lifts on every normalized projective
chart follows, over any square-zero extension. -/
module
public import NcCubic.PaperFixedNormalize
public import NcCubic.PaperFixedTaylor
public import NcCubic.PaperFixedSyzygy
public import NcCubic.PaperFamilyHorizontal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
  (F : Equation N A)

omit [Algebra ℂ A] in
theorem infinitesimal_linear (M : Matrix (Fin N) (Fin N) A) (t : A)
    (he : firstOrder (linearForm M) F.form = C t * F.form) :
    (3 : A) • M = t • (1 : Matrix (Fin N) (Fin N) A) := by
  apply sub_eq_zero.mp
  apply linear_syzygy F
  change ∑ i, linearForm ((3 : A) • M - t • 1) i * pderiv i F.form = 0
  simp only [linear_sub,linear_smul,linear_identity,map_ofNat,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum,F.homogeneous.sum_X_mul_pderiv,nsmul_eq_mul,
    Nat.cast_ofNat]
  change 3 * firstOrder (linearForm M) F.form - C t * (3 * F.form) = 0
  rw [he]
  ring

omit [Algebra ℂ A] in
theorem infinitesimal_scalar (f : A →+* B) (hf : SquareZero f) {g : Change N A}
    (hg : g ∈ stabilizer F) (hg' : Change.base f g = 1) :
    (3 : A) • (g.1.val - 1) = ((g.2 : A)-1) • (1 : Matrix (Fin N) (Fin N) A) := by
  let M := g.1.val - 1
  have hm : g.1.val.map f = 1 := congrArg (fun k : Change N B => k.1.val) hg'
  have hv (i : Fin N) : map f (linearForm M i) = 0 := by
    rw [linear_sub,linear_identity,map_sub,map_X,linear_base,hm,linear_identity,sub_self]
  have hi : (fun i => X i + linearForm M i) = linearForm g.1.val := by
    funext i
    rw [linear_sub,linear_identity,add_sub_cancel]
  have ht := taylor f hf _ hv F.form
  rw [hi,(mem_stabilizer_iff F g).mp hg] at ht
  apply infinitesimal_linear F
  rw [map_sub,map_one]
  linear_combination -ht

theorem unique_lift (hN : 0 < N) (L : Functional N)
    (f : A →+* B) (hf : SquareZero f) (g h : Normalized F L)
    (he : Change.base f g.val = Change.base f h.val) : g = h := by
  let k := g.val * h.val⁻¹
  have hk : k ∈ stabilizer F := (stabilizer F).mul_mem g.property.1
    ((stabilizer F).inv_mem h.property.1)
  have hk' : Change.base f k = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have ht := infinitesimal_scalar F f hf hk hk'
  have hmul : k.1.val * h.val.1.val = g.val.1.val := congrArg
    (fun z : Change N A => z.1.val) (inv_mul_cancel_right g.val h.val)
  have hm := congrArg (fun M => M * h.val.1.val) ht
  simp only [smul_mul_assoc,sub_mul,hmul,one_mul] at hm
  have hzero : (k.2 : A) - 1 = 0 := by
    have hx := congrArg (measure L) hm
    simpa only [map_smul,map_sub,g.property.2,h.property.2,sub_self,mul_zero,smul_eq_mul,
      mul_one] using hx.symm
  rw [hzero,zero_smul] at hm
  apply Subtype.ext
  apply same_lift F hN g.property.1 h.property.1
  apply Units.ext
  apply sub_eq_zero.mp
  ext i j
  have hh := congrFun (congrFun hm i) j
  apply (nat_unit (A := A) 3 (by decide)).mul_left_cancel
  rw [Nat.cast_ofNat]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,mul_zero] using hh

end NcCubic.Paper.ProjectiveAut
