/- Local frames for the tautological line O(-1), and the actual
tensor product with the exterior cube. -/
module
public import NcCubic.PaperFamilyEquation
public import NcCubic.PaperFamilyWeights
public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
open scoped TensorProduct
variable {N : ℕ} {A : Type*} [CommRing A]

namespace Equation
variable (F : Equation N A)

def line : Submodule A (Form N A) := Submodule.span A {F.form}
def generator : F.line := ⟨F.form,Submodule.mem_span_singleton_self _⟩

theorem mem_line {G : Form N A} : G ∈ F.line ↔ ∃ a : A, a • F.form = G :=
  Submodule.mem_span_singleton

theorem scale_form (u : Aˣ) : (F.scale u).form = (u : A) • F.form := (smul_eq_C_mul _ _).symm

theorem scale_line (u : Aˣ) : (F.scale u).line = F.line := by
  apply le_antisymm
  · rw [line,Submodule.span_singleton_le_iff_mem,F.mem_line]
    exact ⟨u,F.scale_form u |>.symm⟩
  · rw [line,Submodule.span_singleton_le_iff_mem,mem_line]
    exact ⟨↑u⁻¹,by rw [scale_form,smul_smul,Units.inv_mul,one_smul]⟩

theorem line_eq_iff (hN : 0 < N) (G : Equation N A) :
    G.line = F.line ↔ ∃! u : Aˣ, G = F.scale u := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := F.mem_line.mp (show G.form ∈ F.line by rw [← he]; exact G.generator.property)
    obtain ⟨b,hb⟩ := G.mem_line.mp (show F.form ∈ G.line by rw [he]; exact F.generator.property)
    have hab : a*b = 1 := G.form_injective hN (by simp only [mul_smul,hb,ha,one_smul])
    let u : Aˣ := ⟨a,b,hab,(mul_comm _ _).trans hab⟩
    refine ⟨u,Equation.ext ((F.scale_form u).trans ha).symm,?_⟩
    intro v hv
    apply Units.ext
    exact F.form_injective hN (((F.scale_form v).symm.trans (congrArg form hv).symm).trans ha.symm)
  · rintro ⟨u,rfl,_⟩
    exact F.scale_line u

def lineFrame (hN : 0 < N) : A ≃ₗ[A] F.line :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton A _ F.form).codRestrict F.line (fun a =>
      F.mem_line.mpr ⟨a,rfl⟩))
    ⟨fun _ _ h => F.form_injective hN (congrArg Subtype.val h),by
      intro y
      obtain ⟨a,ha⟩ := F.mem_line.mp y.property
      exact ⟨a,Subtype.ext ha⟩⟩

theorem lineFrame_one (hN : 0 < N) : F.lineFrame hN 1 = F.generator :=
  Subtype.ext (one_smul A F.form)

abbrev Bundle := Exterior N A ⊗[A] F.line

def frame (hN : 0 < N) : Exterior N A ≃ₗ[A] F.Bundle :=
  (TensorProduct.rid A _).symm.trans
    (TensorProduct.congr (LinearEquiv.refl A _) (F.lineFrame hN))

theorem frame_apply (hN : 0 < N) (P : Exterior N A) :
    F.frame hN P = P ⊗ₜ[A] F.generator := by
  rw [frame,LinearEquiv.trans_apply,TensorProduct.rid_symm_apply,
    TensorProduct.congr_tmul,lineFrame_one,LinearEquiv.refl_apply]

def onOverlap (G : Equation N A) (h : G.line = F.line) : G.Bundle ≃ₗ[A] F.Bundle :=
  TensorProduct.congr (LinearEquiv.refl A _) (LinearEquiv.ofEq _ _ h)

theorem frame_scale (hN : 0 < N) (u : Aˣ) (P : Exterior N A) :
    F.onOverlap (F.scale u) (F.scale_line u)
      ((F.scale u).frame hN ((↑u⁻¹ : A) • P)) = F.frame hN P := by
  have he : LinearEquiv.ofEq _ _ (F.scale_line u) (F.scale u).generator =
      (u : A) • F.generator := Subtype.ext (F.scale_form u)
  rw [onOverlap,frame_apply,frame_apply,TensorProduct.congr_tmul,he,
    LinearEquiv.refl_apply,← TensorProduct.smul_tmul,smul_smul,Units.mul_inv,one_smul]

end Equation
end NcCubic.Paper.Family
