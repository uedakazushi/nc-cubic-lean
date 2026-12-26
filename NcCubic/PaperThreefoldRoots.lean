/- The reduced centre of the residual scheme in ex:pg-fermat-threefold-leaves-zeros.
Evaluation at the three roots of 1 + c³ gives the product isomorphism on
the actual affine slice, including injectivity by separability. -/
module
public import NcCubic.PaperThickening
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open FermatThickening

def cubic : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C (-1)

theorem cubic_ne : cubic ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) _

theorem simple : cubic.Separable :=
  Polynomial.separable_X_pow_sub_C _ (by norm_num) (by norm_num)

open scoped Classical in
def centers : Finset ℂ := cubic.roots.toFinset

abbrev Root := ↥centers

theorem card_root : Fintype.card Root = 3 := by
  rw [Fintype.card_coe,centers,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots simple),
    ← (IsAlgClosed.splits cubic).natDegree_eq_card_roots,cubic,Polynomial.natDegree_X_pow_sub_C]

theorem mem_center (c : ℂ) : c ∈ centers ↔ 1 + c ^ 3 = 0 := by
  rw [centers,Multiset.mem_toFinset,Polynomial.mem_roots cubic_ne,Polynomial.IsRoot.def]
  simp [cubic,add_comm]

open MvPolynomial

abbrev J := Ideal.span ({centralEquation 2} : Set (Central 2))
abbrev I := sliceIdeal J 0
abbrev Base := Slice J 0
abbrev q := Ideal.Quotient.mk I

theorem q_zero : q (X 0) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one q,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem q_cube : 1 + q (X 1)^3 = 0 := by
  have hz : q (centralEquation 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rwa [centralEquation,Fin.sum_univ_two,map_add,map_pow,map_pow,q_zero,one_pow] at hz

def param : Polynomial ℂ →+* Base :=
  Polynomial.eval₂RingHom (q.comp C) (q (X 1))

theorem param_C (c : ℂ) : param (Polynomial.C c) = q (C c) := Polynomial.eval₂_C _ _

theorem param_X : param Polynomial.X = q (X 1) := Polynomial.eval₂_X _ _

theorem param_surjective : Function.Surjective param := by
  let g : Central 2 →+* Polynomial ℂ := eval₂Hom Polynomial.C ![1,Polynomial.X]
  have he : param.comp g = q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,show g (C c) = Polynomial.C c from eval₂Hom_C _ _ _,param_C]
    · intro i
      rw [RingHom.comp_apply,show g (X i) = ![1,Polynomial.X] i from eval₂Hom_X' _ _ _]
      fin_cases i
      · exact (map_one _).trans q_zero.symm
      · exact param_X
  intro b
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨g p,DFunLike.congr_fun he p⟩

def specialize (r : Root) : Base →+* ℂ :=
  Ideal.Quotient.lift I (eval ![1,r.val]) (by
    have h : I ≤ RingHom.ker (eval ![1,r.val]) := by
      rw [I,sliceIdeal,J,sup_le_iff,Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.mem_ker]
      simp [centralEquation,Fin.sum_univ_two,(mem_center _).mp r.property]
    exact fun _ hp => RingHom.mem_ker.mp (h hp))

theorem specialize_q (r : Root) (p : Central 2) : specialize r (q p) = eval ![1,r.val] p := by
  rw [specialize,Ideal.Quotient.lift_mk]

theorem specialize_param (r : Root) (p : Polynomial ℂ) :
    specialize r (param p) = p.eval r.val := by
  have he : (specialize r).comp param = Polynomial.evalRingHom r.val := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [param_C,specialize_q]
    · simp [param_X,specialize_q]
  exact DFunLike.congr_fun he p

def centerIso : Base ≃+* (Root → ℂ) := by
  classical
  apply RingEquiv.ofBijective (RingHom.pi specialize)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨p,rfl⟩ := param_surjective b
    by_cases hp : p = 0
    · exact hp ▸ map_zero _
    have hd : cubic ∣ p := by
      rw [IsAlgClosed.dvd_iff_roots_le_roots cubic_ne hp,
        Multiset.le_iff_subset (Polynomial.nodup_roots simple)]
      intro c hc
      let r : Root := ⟨c,Multiset.mem_toFinset.mpr hc⟩
      rw [Polynomial.mem_roots hp,Polynomial.IsRoot.def]
      exact (specialize_param r p).symm.trans (congrFun hb r)
    obtain ⟨a,rfl⟩ := hd
    rw [map_mul,cubic,map_sub,map_pow,param_X,param_C,map_neg,map_one,map_neg,map_one,
      sub_neg_eq_add,add_comm,q_cube,zero_mul]
  · intro b
    refine ⟨param (Lagrange.interpolate Finset.univ Subtype.val b),?_⟩
    funext r
    exact (specialize_param r _).trans (Lagrange.eval_interpolate_at_node b
      Subtype.val_injective.injOn (Finset.mem_univ r))

theorem centerIso_q (p : Central 2) (r : Root) :
    centerIso (q p) r = eval ![1,r.val] p := specialize_q _ _

end NcCubic.Paper.Threefold
