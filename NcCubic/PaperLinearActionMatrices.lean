/- Composition of possibly singular representatives. A representative
of an inverse forces the original matrix to be a unit. We then recover
the scalar by which it pulls back the equation. -/
module
public import NcCubic.PaperLinearActionRigidity

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {N n : ℕ}

theorem substitution_eval (g : Mat N) (p : Form N ℂ) (x : Fin N → ℂ) :
    eval x (aeval (linearForm g) p) = eval (g.mulVec x) p := by
  have he : (eval x).comp (aeval (linearForm g)).toRingHom = eval (g.mulVec x) := by
    ext
    · simp
    · simp [linear_eval]
  exact congrArg (fun r => r p) he

theorem substitution (g : GLN N ℂ) : aeval (linearForm g.val) = transform g⁻¹ := by
  rw [transform,inv_inv]

theorem substitution_ne (g : GLN N ℂ) {p : Form N ℂ} (hp : p ≠ 0) :
    aeval (linearForm g.val) p ≠ 0 := by
  rw [substitution]
  intro he
  have hh := congrArg (transform g) he
  rw [← AlgHom.comp_apply,← transform_mul,mul_inv_cancel,transform_one,
    AlgHom.id_apply,map_zero] at hh
  exact hp hh

variable (F : Equation (n+1) ℂ) {φ ψ : Aut (over F)} {g k : Mat (n+1)}

theorem Represents.mul (h : Represents F φ g) (h' : Represents F ψ k) :
    Represents F (φ*ψ) (g*k) := by
  intro x hx he
  obtain ⟨hy,hy'⟩ := h'.apply F x hx he
  obtain ⟨hz,hz'⟩ := h (k.mulVec x) hy (h'.form F x he)
  rw [Aut.mul_asIso,Iso.trans_hom,Over.comp_left,Scheme.Hom.comp_apply,
    hy',← Matrix.mulVec_mulVec]
  exact ⟨hz,hz'⟩

theorem Represents.scalar (hN : 3 ≤ n+1) (h : Represents F 1 g) :
    ∃ u : ℂˣ, g = (Family.scalar (n+1) u).val := by
  apply scalar_on_cone F hN g
  intro x hx he
  obtain ⟨hy,hy'⟩ := h x hx he
  exact ⟨hy,(embedding_point F x hx he).symm.trans hy'⟩

theorem Represents.unit (hN : 3 ≤ n+1) (h : Represents F φ g)
    (h' : Represents F φ⁻¹ k) : IsUnit g := by
  have hid := h'.mul F h
  rw [inv_mul_cancel] at hid
  obtain ⟨u,he⟩ := hid.scalar F hN
  have hu : IsUnit (k*g) := he.symm ▸ (Family.scalar (n+1) u).isUnit
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu)

theorem Represents.member (hN : 3 ≤ n+1) {M : GLN (n+1) ℂ} (h : Represents F φ M.val) :
    Matrix.ProjGenLinGroup.mk M ∈ ProjectiveAut.group F := by
  let p := aeval (linearForm M.val) F.form
  have hf := (cubic_prime F hN).ne_zero
  have hp : p ≠ 0 := substitution_ne M hf
  have hd : p.IsHomogeneous 3 := by
    unfold p
    rw [substitution]
    exact transform_homogeneous F.homogeneous M⁻¹
  obtain ⟨a,ha⟩ := cone_dvd F hN (p := p) fun x hx =>
    (substitution_eval M.val F.form x).trans (h.form F x hx)
  have ha0 := right_ne_zero_of_mul (ha ▸ hp : F.form * a ≠ 0)
  have deg := hd.totalDegree hp
  rw [ha,totalDegree_mul_of_isDomain hf ha0,F.homogeneous.totalDegree hf] at deg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have hn : constantCoeff a ≠ 0 := fun hz => ha0 (hc.trans ((congrArg C hz).trans (map_zero C)))
  exact (ProjectiveAut.mem_group F M).mpr ⟨Units.mk0 _ hn,
    ha.trans ((congrArg (F.form * ·) hc).trans (mul_comm _ _))⟩

end NcCubic.Paper.LinearAction
