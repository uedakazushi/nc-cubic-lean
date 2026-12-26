/- Polynomiality of the numerator of the adjunction form after
clearing chart denominators. -/
module

public import NcCubic.PaperCILift

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open LowTwist LowTwist.Variety MvPolynomial
variable {r n p : ℕ} (Z : Variety r n)

theorem remaining_mem (A : MultilinearMap ℂ (fun _ : Fin p => Vec r) ℂ) :
    (fun s : Z.Args p => A s.v) ∈ Z.tensors p := by
  refine ⟨fun I => C (A (δ ∘ I)),?_⟩
  ext s
  let g (i : Fin p) (j : Idx r) := s.v i j • δ j
  have he : (fun i => ∑ j, g i j) = s.v := funext fun i => expansion (s.v i)
  have h := A.map_sum (α := fun _ => Idx r) g
  rw [he] at h
  refine Eq.trans ?_ h.symm
  change ∑ I : Fin p → Idx r, eval s.x.coord (C (A (δ ∘ I))) * ∏ i, s.v i (I i) = _
  apply Finset.sum_congr rfl
  intro I _
  rw [eval_C,mul_comm]
  exact (A.map_smul_univ (fun i => s.v i (I i)) (δ ∘ I)).symm

variable {Z} (D : Orientation Z p) (W : Z.Index → Vec r)

theorem radial_mem (y z : Vec r) :
    (fun s : Z.Args p => Ω D W s.v s.x.coord y z) ∈ Z.tensors p := by
  let F (j : Idx r) : Z.Value p := fun s => remaining D W (δ j) y z s.v
  have hm : ∑ j, (X j : S r) • F j ∈ Z.tensors p :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (remaining_mem _ _))
  convert hm using 1
  funext s
  simp only [F,Finset.sum_apply,smul_value,eval_X,remaining_apply]
  let i : Z.Index ⊕ Fin 3 ⊕ Fin p := .inr (.inl 0)
  have he (u : Vec r) :
      Function.update (slots W s.v y y z) i u = slots W s.v u y z := by
    funext j
    rcases j with j|j|j
    · simp [i,slots]
    · fin_cases j <;> simp [i,slots]
    · simp [i,slots]
  unfold Ω
  conv_lhs => rw [← he s.x.coord,← expansion s.x.coord,D.det.map_update_sum]
  simp_rw [D.det.map_update_smul,he,smul_eq_mul]

variable (f : Entries Z) (a : Idx r)

theorem clear_lift : ∃ (m : ℕ) (g : Idx r → Idx r → S r),
    ∀ (x : Z.Point) (ha : x.coord a ≠ 0) j k,
      x.coord a ^ m * lift f x a ha j k = eval x.coord (g j k) := by
  choose m g hg using fun j k => Z.clear_function a (f a j k)
  let N := ∑ j, ∑ k, m j k
  refine ⟨N,fun j k => X a ^ (N - m j k) * X a ^ 2 * g j k,fun x ha j k => ?_⟩
  have h : m j k ≤ N := le_trans
    (Finset.single_le_sum (f := m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    (Finset.single_le_sum (f := fun l => ∑ i, m l i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))
  rw [map_mul,map_mul,map_pow,map_pow,eval_X,← hg j k x ha,lift]
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_add]
  ring

theorem clear_density : ∃ (m : ℕ) (g : Z.tensors p),
    ∀ (s : Z.Args p) (ha : s.x.coord a ≠ 0),
      s.x.coord a ^ m * density D W s.v s.x.coord (lift f s.x a ha) = g.val s := by
  obtain ⟨m,g,hg⟩ := clear_lift f a
  let F (j k : Idx r) : Z.Value p := fun s => Ω D W s.v s.x.coord (δ j) (δ k)
  have hm : ∑ j, ∑ k, g j k • F j k ∈ Z.tensors p :=
    Submodule.sum_mem _ (fun j _ => Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (radial_mem D W _ _)))
  refine ⟨m,⟨_,hm⟩,fun s ha => ?_⟩
  simp only [density,Finset.mul_sum,Finset.sum_apply,smul_value,← mul_assoc,hg s.x ha,F]

end NcCubic.Paper.Adjunction
