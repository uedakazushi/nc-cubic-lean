/- Global linear functionals on the affine cotangent module evaluate
at normalized points as actual tangent vectors to the affine cone. -/
module

public import NcCubic.PaperVanishingCoordinates
public import NcCubic.PaperVanishingClosed

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial TrivSqZeroExt
attribute [local instance] MvPolynomial.gradedAlgebra

variable {r n : ℕ} {Z : Variety r n}
    (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0) (h : x.coord a = 1)

abbrev Cov (Z : Variety r n) (a : Idx r) := Module.Dual (Z.R a) (Omega (Z.kMap a))

variable (l : Z.Cov a)

def pointVector : Vec r :=
  fun j => cEv x a ha (l (LowTwist.d (Z.kMap a) (Z.ratio a j)))

include h in
theorem pointVector_eval (f : S r) :
    eval x.coord (D (pointVector x a ha l) f) =
      cEv x a ha (l (LowTwist.d (Z.kMap a) (Z.sectionsMap a f))) := by
  let := (Z.kMap a).toAlgebra
  induction f using MvPolynomial.induction_on with
  | C z =>
    have he : Z.sectionsMap a (C z) = algebraMap ℂ (Z.R a) z := Z.sections_coeff a z
    rw [D_C,he,Derivation.map_algebraMap,map_zero,map_zero,map_zero]
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,map_add,map_add,map_add,map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      D_X,eval_C,hf,map_mul,Derivation.leibniz,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,cEv_id _ _ h,cEv_id _ _ h]
    rfl

include h in
theorem pointVector_tangent : pointVector x a ha l ∈ tangent x := by
  rw [mem_tangent]
  ext i
  have he : Z.sectionsMap a (Z.F i) = 0 := by
    rw [← RingHom.mem_ker,Z.sections_ker]
    exact Ideal.mem_sup_left (by
      rw [← Z.presentation.ideal]
      exact Ideal.subset_span (Set.mem_range_self i))
  have hd := pointVector_eval x a ha h l (Z.F i)
  rw [he,map_zero,map_zero,map_zero,D_apply] at hd
  simpa [grad,jac,Matrix.mulVec,dotProduct,mul_comm] using hd

theorem pointVector_zero : pointVector x a ha l a = 0 := by
  let := (Z.kMap a).toAlgebra
  have he : Z.ratio a a = 1 := by
    rw [ratio,← sub_eq_zero,← map_one (Z.sectionsMap a),← map_sub,
      ← RingHom.mem_ker,Z.sections_ker]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  rw [pointVector,he,Derivation.map_one_eq_zero,map_zero,map_zero]

include h in
theorem pointVector_jet (f : Z.R a) :
    (cJet x a ha (pointVector_tangent x a ha h l) f).snd =
      cEv x a ha (l (LowTwist.d (Z.kMap a) f)) := by
  obtain ⟨f,rfl⟩ := Z.sections_surjective a f
  rw [cJet_map,normal_id _ _ h, ← pointVector_eval x a ha h]
  have hd : dn x a (pointVector x a ha l) = pointVector x a ha l := by
    rw [dn,h,pointVector_zero,zero_mul,zero_smul,inv_one,one_smul,sub_zero]
  rw [hd]
  rfl

end NcCubic.Paper.LowTwist.Variety
