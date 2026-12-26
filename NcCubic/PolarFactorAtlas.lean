/- A finite family of local representatives of a projective
automorphism, homogenized to one common degree. -/
module
public import NcCubic.PolarCharts
public import NcCubic.PolarDepthInterface

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Family LinearAction MvPolynomial CategoryTheory
set_option maxHeartbeats 550000

variable {n : ℕ} (F : Equation (n+1) ℂ) (φ : Aut (over F))

theorem finite_charts :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Tuple (n+1)), (∀ i, Chart F φ (p i)) ∧
      ∀ x : Vec (n+1), x ≠ 0 → eval x F.form = 0 → ∃ i a, eval x (p i a) ≠ 0 := by
  classical
  let U : Set (S (n+1)) := {f | ∃ p, Chart F φ p ∧ ∃ a, p a = f}
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := S (n+1)) U).mp (IsNoetherian.noetherian _)
  have h (i : t) : ∃ p, Chart F φ p ∧ ∃ a, p a = i.val := ht i.property
  choose p hp ha using h
  refine ⟨t,inferInstance,p,hp,?_⟩
  intro x hx hf
  by_contra! hz
  have hle : Ideal.span U ≤ RingHom.ker (eval x) := by
    change Ideal.span U = Ideal.span (t : Set (S (n+1))) at he
    rw [he]
    apply Ideal.span_le.mpr
    intro f hft
    obtain ⟨a,rfl'⟩ := ha ⟨f,hft⟩
    change p ⟨f,hft⟩ a = f at rfl'
    exact RingHom.mem_ker.mpr (rfl' ▸ hz ⟨f,hft⟩ a)
  obtain ⟨q,hq,hxq⟩ := chart_at F φ x hx hf
  apply hxq
  funext i
  exact hle (Ideal.subset_span (show q i ∈ U from ⟨q,hq,i,rfl⟩))

structure Columns (ι : Type) (d : ℕ) (p : ι → Tuple (n+1)) : Prop where
  pos : 0 < d
  hom : ∀ i a, (p i a).IsHomogeneous d
  par : ∀ i j, Parallel (reduce F (p i)) (reduce F (p j))
  represents : ∀ i, Describes F φ (p i)
  cover : ∀ x : Vec (n+1), x ≠ 0 → eval x F.form = 0 → ∃ i a, eval x (p i a) ≠ 0

theorem uniform_charts (hN : 3 ≤ n+1) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ℕ) (p : ι → Tuple (n+1)), Columns F φ ι d p := by
  classical
  obtain ⟨ι,f,p,hp,hc⟩ := finite_charts F φ
  choose e _ he using fun i => (hp i).homogeneous
  let d := Finset.univ.sup e + 1
  have hed (i) : e i ≤ d := Nat.le_succ_of_le (Finset.le_sup (f := e) (Finset.mem_univ i))
  let J := ι × Fin (n+1)
  let u (j : J) : S (n+1) := X j.2 ^ (d - e j.1)
  let q (j : J) : Tuple (n+1) := fun a => u j * p j.1 a
  have hq (j : J) : reduce F (q j) = Q F (u j) • reduce F (p j.1) := by
    funext a
    exact map_mul (Q F) _ _
  refine ⟨J,inferInstance,d,q,Nat.succ_pos _,?_,?_,?_,?_⟩
  · intro j a
    have h := ((isHomogeneous_X ℂ j.2).pow (d - e j.1)).mul (he j.1 a)
    simpa only [one_mul,mul_one,Nat.sub_add_cancel (hed j.1)] using h
  · intro i j
    rw [hq,hq]
    exact (((hp i.1).parallel hN (hp j.1).formula).symm.smul _).symm.smul _
  · intro j
    apply (hp j.1).describes hN
    rw [hq]
    exact ((hp j.1).parallel hN (hp j.1).formula).smul _
  · intro x hx hf
    obtain ⟨i,a,ha⟩ := hc x hx hf
    obtain ⟨b,hb⟩ := exists_ne x hx
    refine ⟨(i,b),a,?_⟩
    change eval x ((X b)^(d-e i) * p i a) ≠ 0
    rw [map_mul,map_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ hb) ha

end NcCubic.Paper.Polar.Formal
