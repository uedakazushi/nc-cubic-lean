/- A pair of vectors for each rank-two block, with its actual alternating
sharp map and its normalization relative to the three-coordinate volume. -/
module
public import NcCubic.PaperLogTwist
public import NcCubic.PaperLogPower

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial Module ExteriorAlgebra
variable {k m : ℕ}

/-- The pair realizes the block bivector. At a zero of the block gradient
the zero pair handles the rank drop. -/
structure Frame (g : Triple) where
  pair : Fin 2 → Triple
  last : Triple
  cross : pair 0 ⨯₃ pair 1 = g
  regular : g ≠ 0 → g ⬝ᵥ last = 1
  singular : g = 0 → pair 0 = 0

theorem frame_exists (g : Triple) : Nonempty (Frame g) := by
  classical
  by_cases hg : g = 0
  · exact ⟨⟨0,0,by simp [hg],fun h => (h hg).elim,fun _ => rfl⟩⟩
  · have hn : (crossProduct g).range ≠ ⊥ := by
      intro h
      have hr := cross_rank g
      rw [h] at hr
      simp [hg] at hr
    obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    rw [cross_range hg] at hu
    have hgu : g ∈ (crossProduct u).range := by
      rw [cross_range hu0, LinearMap.mem_ker]
      change u ⬝ᵥ g = 0
      rw [dotProduct_comm]
      exact hu
    obtain ⟨v,hv⟩ := hgu
    have hφ : form g ≠ 0 := (dotProductEquiv ℂ _).map_ne_zero_iff.mpr hg
    obtain ⟨w,hw⟩ := LinearMap.surjective hφ 1
    exact ⟨⟨![u,v],w,hv,fun _ => hw,fun h => (hg h).elim⟩⟩

def frame (g : Triple) : Frame g := Classical.choice (frame_exists g)

theorem Frame.det {g : Triple} (f : Frame g) (h : g ≠ 0) :
    Matrix.det ![f.pair 0, f.pair 1, f.last] = 1 := by
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
    f.cross, dotProduct_comm, f.regular h]

def embed (m : ℕ) (s : Fin k) (u : Triple) : Space k m := extend (Pi.single s u)

@[simp] theorem embed_center (s : Fin k) (u : Triple) (i : Fin m) :
    embed m s u (.inr i) = 0 := rfl

theorem embed_block (s : Fin k) (u : Triple) (t : Fin k) (i : Fin 3) :
    embed m s u (.inl (t,i)) = if t = s then u i else 0 := by
  simp [embed,extend,Pi.single_apply,ite_apply]

@[simp] theorem embed_zero (s : Fin k) : embed m s 0 = 0 := by
  funext i
  rcases i with ⟨t,l⟩|l <;> simp [embed_block]

theorem form_embed (s : Fin k) (u : Triple) (v : Space k m) :
    form v (embed m s u) = u ⬝ᵥ block v s := by
  rw [embed, form_extend]
  rw [Finset.sum_eq_single s]
  · simp [dotProduct_comm u]
  · intro t _ ht
    simp [ht]
  · simp

def blockPair (m : ℕ) (A : Fin k → Triple) (s : Fin k) (i : Fin 2) :=
  embed m s ((frame (A s)).pair i)

/-- This decomposition acts on every covector by precisely the block
Poisson tensor. -/
theorem sharp_eq_pairs (A : Fin k → Triple) (φ : Dual ℂ (Space k m)) :
    sharp m A φ = ∑ s, φ (blockPair m A s 0) • blockPair m A s 1 -
      ∑ s, φ (blockPair m A s 1) • blockPair m A s 0 := by
  obtain ⟨v,rfl⟩ := (dotProductEquiv ℂ _).surjective φ
  rw [sharp_form]
  simp only [blockPair,form_embed]
  funext i
  rcases i with ⟨s,i⟩|i
  · simp [Pi.sub_apply,Finset.sum_apply,embed_block,extend]
    have h := cross_cross_eq_smul_sub_smul ((frame (A s)).pair 0) ((frame (A s)).pair 1) (block v s)
    rw [(frame (A s)).cross] at h
    exact congrFun h i
  · simp [Pi.sub_apply,Finset.sum_apply,extend]

def blockTensor (m : ℕ) (A : Fin k → Triple) :=
  ∑ s, ιMulti ℂ 2 (blockPair m A s)

end NcCubic.Paper.Log
