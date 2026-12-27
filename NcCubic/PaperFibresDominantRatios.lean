/- The graph of a family of fractions with a common denominator, including
the power of that denominator dictated by each weight. -/
module
public import NcCubic.PaperFibresDominantChevalley

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial Filter Topology
variable {σ I : Type} (F D P : MvPolynomial σ ℂ) (A : I → MvPolynomial σ ℂ) (d : I → ℕ)

def graphEquations : Set (MvPolynomial (σ ⊕ I) ℂ) :=
  insert (rename Sum.inl F) (Set.range fun i : I =>
    rename Sum.inl (A i) - X (.inr i) * rename Sum.inl P ^ d i)

def represented (z : I → ℂ) : Prop :=
  ∃ x, eval x F = 0 ∧ eval x D ≠ 0 ∧ (fun i => eval x (A i) / eval x P ^ d i) = z

theorem eval_source (x : σ → ℂ) (z : I → ℂ) :
    eval (Sum.elim x z) (rename Sum.inl F) = eval x F :=
  eval_rename _ _ _

theorem graph_iff (hn : ∀ x, eval x F = 0 → eval x D ≠ 0 → eval x P ≠ 0)
    (z : I → ℂ) : represented F D P A d z ↔
      hasSolution (graphEquations F P A d) (rename Sum.inl D) z := by
  simp only [represented,hasSolution,graphEquations,eval_source,
    Set.forall_mem_insert,Set.forall_mem_range,map_sub,map_mul,eval_X,map_pow,sub_eq_zero,
    Sum.elim_inr]
  apply exists_congr
  intro x
  constructor
  · rintro ⟨hx,hd,he⟩
    refine ⟨hd,hx,fun i => ?_⟩
    exact (div_eq_iff (pow_ne_zero _ (hn x hx hd))).mp (congrFun he i)
  · rintro ⟨hd,hx,he⟩
    exact ⟨hx,hd,funext fun i => (div_eq_iff (pow_ne_zero _ (hn x hx hd))).mpr (he i)⟩

theorem general_ratios [Finite σ] [Fintype I] {z : I → ℂ}
    (hn : ∀ x, eval x F = 0 → eval x D ≠ 0 → eval x P ≠ 0)
    (h : ∀ᶠ y in 𝓝 z, represented F D P A d y) : DenseOpen (represented F D P A d) :=
  (general_solution _ _ (z := z) (h.mono fun y hy => (graph_iff F D P A d hn y).mp hy)).mono
    fun y hy => (graph_iff F D P A d hn y).mpr hy

end NcCubic.Paper.Fibres.Dominant
