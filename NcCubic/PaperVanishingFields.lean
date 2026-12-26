/- Every tangent vector at a nonzero point extends to a polynomial
tangent vector field. Brackets of two such fields are tangent. -/
module

public import NcCubic.PaperVanishingDirection

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial Matrix
variable {r n : ℕ} {Z : Variety r n}

abbrev FieldVec (r : ℕ) := Idx r → S r
def atPoint (x : Z.Point) (V : FieldVec r) : Vec r := eval x.coord ∘ V
def diff (x : Z.Point) (v : Vec r) (V : FieldVec r) : Vec r :=
  eval x.coord ∘ D v ∘ V

theorem eval_project (x : Z.Point) (e : Z.Index ↪ Idx r) (v : Vec r) :
    atPoint x (project Z.jac e (C ∘ v)) = project (grad x) e v := by
  have hm := (eval x.coord).map_adjugate (minorMatrix Z.jac e)
  change (minorMatrix Z.jac e).adjugate.map (eval x.coord) =
    (minorMatrix (grad x) e).adjugate at hm
  have hv : (eval x.coord) ∘ (C ∘ v) = v := funext fun _ => eval_C _
  have hw : (eval x.coord) ∘ (Z.jac *ᵥ (C ∘ v)) = grad x *ᵥ v := by
    ext i
    rw [Function.comp_apply,RingHom.map_mulVec,hv]
    rfl
  ext j
  simp only [atPoint,project,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_sub,map_mul,eval_C,RingHom.map_det,insertVec,Finset.sum_apply,map_sum,
    Pi.single_apply,apply_ite,map_one,map_zero,RingHom.map_mulVec,hm,hw]
  rfl

theorem field_extend (x : Z.Point) (v : Vec r) (hv : v ∈ tangent x) :
    ∃ V : FieldVec r, Z.jac *ᵥ V = 0 ∧ atPoint x V = v := by
  obtain ⟨e,he⟩ := exists_minor x
  rw [RingHom.map_det] at he
  let δ := (minorMatrix (grad x) e).det
  refine ⟨(C δ⁻¹ : S r) • project Z.jac e (C ∘ v),?_,?_⟩
  · rw [mulVec_smul,project_ker,smul_zero]
  · have h := eval_project x e v
    rw [project_eq _ _ ((mem_tangent x).mp hv)] at h
    ext j
    change eval x.coord (C δ⁻¹ * _) = _
    rw [map_mul,eval_C]
    change δ⁻¹ * atPoint x (project Z.jac e (C ∘ v)) j = _
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact inv_mul_cancel_left₀ he _

theorem diff_jac (x : Z.Point) (v : Vec r) {W : FieldVec r} (hW : Z.jac *ᵥ W = 0)
    (i : Z.Index) : (grad x *ᵥ diff x v W) i +
      eval x.coord (D v (D (atPoint x W) (Z.F i))) = 0 := by
  have h := congrArg (fun f => eval x.coord (D v f)) (congrFun hW i)
  rw [D_apply (atPoint x W),map_sum,map_sum]
  simp only [mulVec,dotProduct,grad,jac,Matrix.map_apply,Matrix.of_apply,diff,atPoint,
    Function.comp_apply,Derivation.leibniz,D_C,smul_eq_mul,mul_zero,add_zero,
    map_mul,eval_C,← Finset.sum_add_distrib]
  simpa [mulVec,dotProduct,jac,Derivation.leibniz,Finset.sum_add_distrib,mul_comm,add_comm] using h

theorem diff_bracket (x : Z.Point) (v w : Vec r) {V W : FieldVec r}
    (hV : Z.jac *ᵥ V = 0) (hW : Z.jac *ᵥ W = 0)
    (hv : atPoint x V = v) (hw : atPoint x W = w) :
    diff x v W - diff x w V ∈ tangent x := by
  rw [mem_tangent,mulVec_sub,sub_eq_zero]
  ext i
  have h := diff_jac x v hW i
  have k := diff_jac x w hV i
  rw [hw,D_comm] at h
  rw [hv] at k
  exact add_right_cancel (h.trans k.symm)

end NcCubic.Paper.LowTwist.Variety
