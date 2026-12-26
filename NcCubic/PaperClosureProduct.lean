/- Disjoint-variable products of the plane cones have prime defining
ideals. We keep the unsaturated sum of the equations, including its
scheme structure. -/
module
public import NcCubic.JoinProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Join
open scoped Classical
variable {σ ι : Type}

abbrev RingOf (σ : Type) := MvPolynomial σ ℂ

/-- Apply a linear projection coefficientwise in the variables outside
S. Evaluation at x agrees with first freezing S and then projecting. -/
theorem project_coefficients (S : Set σ) (J : Ideal (RingOf σ)) (f : RingOf σ)
    (π : RingOf σ →ₗ[ℂ] RingOf σ) (hπ : ∀ p, π p ∈ J) :
    ∃ g ∈ J, ∀ x, aeval x g = aeval x (π (freeze S x f)) := by
  induction f using MvPolynomial.induction_on generalizing π with
  | C c =>
    exact ⟨_,hπ (C c),fun x => by simp [freeze]⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp π hπ
    obtain ⟨b,hb,eb⟩ := hq π hπ
    exact ⟨_,J.add_mem ha hb,fun x => by rw [map_add,ea,eb]; simp [freeze]⟩
  | mul_X p i hp =>
    by_cases hi : i ∈ S
    · obtain ⟨a,ha,ea⟩ := hp π hπ
      refine ⟨_,J.mul_mem_left (X i) ha,?_⟩
      intro x
      have hfr : freeze S x (p * X i) = x i • freeze S x p := by
        simp [freeze,hi,smul_eq_C_mul,mul_comm]
      rw [map_mul,ea,hfr,map_smul,map_smul,aeval_X,smul_eq_mul]
    · obtain ⟨a,ha,ea⟩ := hp (π.comp (LinearMap.mulRight ℂ (X i))) (fun q => hπ _)
      refine ⟨a,ha,?_⟩
      intro x
      have hfr : freeze S x (p * X i) = freeze S x p * X i := by simp [freeze,hi]
      rw [ea,hfr]
      rfl

theorem vanishing_inter (S : Set σ) (P Q : Set (σ → ℂ))
    (h : ∀ x ∈ P, ∀ y ∈ Q, splice S x y ∈ P ∩ Q) :
    vanishingIdeal ℂ (P ∩ Q) = vanishingIdeal ℂ P ⊔ vanishingIdeal ℂ Q := by
  apply le_antisymm
  · intro f hf
    let J := vanishingIdeal ℂ Q
    let V := J.restrictScalars ℂ
    obtain ⟨W,hW⟩ := V.exists_isCompl
    obtain ⟨g,hg,eg⟩ := project_coefficients S J f (V.projection W hW)
      (Submodule.projection_apply_mem hW)
    have hfg : f - g ∈ vanishingIdeal ℂ P := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      have hm : freeze S x f ∈ V := by
        change freeze S x f ∈ vanishingIdeal ℂ Q
        rw [mem_vanishingIdeal_iff]
        exact fun y hy => (freeze_eval S x y f).trans (mem_vanishingIdeal_iff.mp hf _ (h x hx y hy))
      rw [map_sub,eg,Submodule.projection_apply_of_mem_left hW hm,freeze_eval,splice_self,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hfg,_,hg,sub_add_cancel _ _⟩
  · apply sup_le
    · intro f hf
      exact mem_vanishingIdeal_iff.mpr (fun x hx => mem_vanishingIdeal_iff.mp hf x hx.1)
    · intro f hf
      exact mem_vanishingIdeal_iff.mpr (fun x hx => mem_vanishingIdeal_iff.mp hf x hx.2)

def equations (p : ι → RingOf σ) (I : Finset ι) := Ideal.span (p '' (I : Set ι))

@[simp] theorem equations_empty (p : ι → RingOf σ) : equations p ∅ = ⊥ := by simp [equations]

theorem equations_insert (p : ι → RingOf σ) (i : ι) (I : Finset ι) :
    equations p (insert i I) = equations p I ⊔ Ideal.span {p i} := by
  simp only [equations,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]

theorem independent_exact [Finite σ] {p : ι → RingOf σ} {B : ι → Set σ} (h : Independent p B)
    (I : Finset ι) : equations p I = cone (p := p) I := by
  induction I using Finset.induction_on with
  | empty => simp [cone_eq]
  | @insert i I hi ih =>
    have he : locus p (insert i I) = locus p {i} ∩ locus p I := by ext x; simp [locus]
    have hs : Ideal.span {p i} = cone (p := p) {i} := by
      rw [cone_eq,Finset.coe_singleton,Set.image_singleton,
        ((Ideal.span_singleton_prime (h.prime i).ne_zero).mpr (h.prime i)).radical]
    rw [equations_insert,ih,hs,sup_comm,cone,cone,cone,he]
    symm
    apply vanishing_inter (B i)
    intro x hx y hy
    refine ⟨?_,h.separate hi x y hy⟩
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [h.splice_eval]
    exact hx j (Finset.mem_singleton_self _)

theorem independent_prime [Finite σ] {p : ι → RingOf σ} {B : ι → Set σ} (h : Independent p B)
    (I : Finset ι) : (equations p I).IsPrime :=
  (independent_exact h I).symm ▸ h.prime_cone I

theorem independent_outside [Finite σ] {p : ι → RingOf σ} {B : ι → Set σ} (h : Independent p B)
    {I : Finset ι} {i : ι} (hi : i ∉ I) : p i ∉ equations p I := by
  have he := h.strict hi
  rw [← independent_exact h,← independent_exact h,equations_insert] at he
  intro hm
  exact he.not_ge (sup_le le_rfl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)))

end NcCubic.Paper.Closure
