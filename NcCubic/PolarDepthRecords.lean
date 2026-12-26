/- A Čech 1-cocycle with coefficients in the line of p is sent
to the cokernel of the wedge map. Recording a representative
makes both additivity and the lifting criterion explicit. -/
module
public import NcCubic.PolarDepthTorsion
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
variable {A ι : Type} [CommRing A]
set_option maxHeartbeats 450000

def wedge (p : ι → A) : (ι → A) →ₗ[A] (ι → ι → A) where
  toFun v i j := p i * v j - p j * v i
  map_add' v w := by funext i j; simp only [Pi.add_apply]; ring
  map_smul' a v := by funext i j; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

abbrev Co (p : ι → A) := (ι → ι → A) ⧸ (wedge p).range
abbrev push (p : ι → A) := (wedge p).range.mkQ

def Tracks (p s : ι → A) (w e : ι → ι → A) (z : Co p) : Prop :=
  ∃ (b : ι → ι → A) (v : ι → ι → A), (∀ i j a, w i a * e i j = s i * b j a - s j * b i a) ∧
    (∀ i, wedge p (b i) = s i • v) ∧ push p v = z

namespace Tracks
variable {p s : ι → A} {w e e' : ι → ι → A} {z z' : Co p}

theorem zero : Tracks p s w 0 0 := by
  exact ⟨0,0,by simp,by simp,map_zero _⟩

theorem add (h : Tracks p s w e z) (h' : Tracks p s w e' z') :
    Tracks p s w (e+e') (z+z') := by
  obtain ⟨b,v,hb,hv,rfl⟩ := h
  obtain ⟨b',v',hb',hv',rfl⟩ := h'
  refine ⟨b+b',v+v',?_,?_,map_add _ _ _⟩
  · intro i j a
    simp only [Pi.add_apply,mul_add,hb,hb']
    ring
  · intro i
    rw [Pi.add_apply,map_add,hv,hv',smul_add]

theorem smul (h : Tracks p s w e z) (c : A) : Tracks p s w (c • e) (c • z) := by
  obtain ⟨b,v,hb,hv,rfl⟩ := h
  refine ⟨c • b,c • v,?_,?_,map_smul _ _ _⟩
  · intro i j a
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * hb i j a
  · intro i
    rw [Pi.smul_apply,map_smul,hv,smul_comm]

theorem sum {κ : Type} (U : Finset κ) (u : κ → ι → ι → A) (v : κ → Co p)
    (h : ∀ a, Tracks p s w (u a) (v a)) :
    Tracks p s w (∑ a ∈ U, u a) (∑ a ∈ U, v a) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (zero (p := p) (s := s) (w := w))
  | @insert a U ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

theorem solve (h : Tracks p s w e 0) :
    ∃ b : ι → ι → A, (∀ i j a, w i a * e i j = s i * b j a - s j * b i a) ∧
      ∀ i, Parallel p (b i) := by
  obtain ⟨b,v,hb,hv,hz⟩ := h
  obtain ⟨u,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  refine ⟨fun i => b i - s i • u,?_,?_⟩
  · intro i j a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hb]
    ring
  · intro i a c
    have he : wedge p (b i - s i • u) = 0 := by rw [map_sub,map_smul,hv,sub_self]
    have h0 := sub_eq_zero.mp (show p a * (b i - s i • u) c - p c * (b i - s i • u) a = 0
      from congrFun (congrFun he a) c)
    exact h0.trans (mul_comm _ _)

theorem supported {τ : Type} {t : τ → A} (h : Tracks p s w e z)
    (ht : ∀ i, t i ∈ (Ideal.span (Set.range s)).radical) : z ∈ Formal.supported t (Co p) := by
  obtain ⟨b,v,hb,hv,rfl⟩ := h
  intro i
  obtain ⟨k,hk⟩ := ht i
  refine ⟨k,?_⟩
  generalize t i ^ k = x at hk ⊢
  induction hk using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨i,rfl⟩ := hm
    rw [← map_smul,← hv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b i,rfl⟩
  | zero => rw [zero_smul]
  | add _ _ _ _ hx hy => rw [add_smul,hx,hy,add_zero]
  | smul _ _ _ hx => rw [smul_eq_mul,mul_smul,hx,smul_zero]

end Tracks
end NcCubic.Paper.Polar.Formal
