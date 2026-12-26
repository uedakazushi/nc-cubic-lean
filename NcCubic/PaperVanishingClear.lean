/- Clearing powers of a chart coordinate, first for functions and
then for covariant tensors of any degree. -/
module

public import NcCubic.PaperVanishingCoordinates
public import NcCubic.PaperVanishingProducts

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial Matrix
variable {r n p : ℕ} (Z : Variety r n) (a : Idx r)

theorem clear_function (f : Z.R a) :
    ∃ (m : ℕ) (g : S r), ∀ (x : Z.Point) (ha : x.coord a ≠ 0),
      x.coord a ^ m * cEv x a ha f = eval x.coord g := by
  obtain ⟨f,rfl⟩ := Z.sections_surjective a f
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0,C z,fun x ha => ?_⟩
    rw [pow_zero,one_mul,cEv_map,eval_C,eval_C]
  | add f g hf hg =>
    obtain ⟨m,u,hu⟩ := hf
    obtain ⟨l,v,hv⟩ := hg
    refine ⟨m+l,X a^l * u + X a^m * v,fun x ha => ?_⟩
    rw [map_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,eval_X,← hu x ha,← hv x ha,pow_add]
    ring
  | mul_X f j hf =>
    obtain ⟨m,u,hu⟩ := hf
    refine ⟨m+1,u * X j,fun x ha => ?_⟩
    rw [map_mul,map_mul,map_mul,eval_X,← hu x ha,pow_succ,
      show cEv x a ha (Z.sectionsMap a (X j)) = _ from cEv_ratio x a ha j]
    field_simp

theorem clear_coord (I : Fin p → Idx r) (u : Z.Args p) (ha : u.x.coord a ≠ 0) :
    u.x.coord a ^ (2*p) * (probe u a ha).value (Z.coordWedge a I) = Z.numerator a I u := by
  rw [coordWedge_value,pow_mul]
  let M := Matrix.of fun i j => dn u.x a (u.v j) (I i)
  have he := M.det_smul (u.x.coord a ^ 2)
  rw [Fintype.card_fin] at he
  apply he.symm.trans
  apply congrArg Matrix.det
  ext i j
  simp [M,dn]
  field_simp

set_option maxHeartbeats 500000 in
theorem clear_form (w : Z.chartForms a p) :
    ∃ (m : ℕ) (g : Z.tensors p), ∀ (u : Z.Args p) (ha : u.x.coord a ≠ 0),
      u.x.coord a ^ m * (probe u a ha).value w = g.val u := by
  induction w using chart_induction Z a with
  | base I =>
    exact ⟨2*p,⟨_,Z.numerator_mem a I⟩,Z.clear_coord a I⟩
  | zero => exact ⟨0,0,fun u ha => by rw [map_zero,mul_zero]; rfl⟩
  | add w t hw ht =>
    obtain ⟨m,g,hg⟩ := hw
    obtain ⟨l,h,hh⟩ := ht
    refine ⟨m+l,(X a:S r)^l • g + (X a:S r)^m • h,fun u ha => ?_⟩
    rw [map_add,pow_add]
    change _ = ((X a:S r)^l • g.val) u + ((X a:S r)^m • h.val) u
    rw [smul_value,smul_value,map_pow,map_pow,eval_X,← hg u ha,← hh u ha]
    ring
  | smul c w hw =>
    obtain ⟨m,g,hg⟩ := hw
    obtain ⟨l,f,hf⟩ := Z.clear_function a c
    refine ⟨m+l,f • g,fun u ha => ?_⟩
    rw [Probe.value_smul,pow_add]
    change _ * (cEv u.x a ha c * _) = (f • g.val) u
    rw [smul_value,← hg u ha,← hf u.x ha]
    ring

end NcCubic.Paper.LowTwist.Variety
