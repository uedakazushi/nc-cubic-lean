/- Numerical identities for thm:pg-fermat-relative-count and cor:pg-generic.
These concern the dimension formulas only, independently of the geometry. -/
module

@[expose] public section
namespace NcCubic.FermatDimensions

/-- Sum of Grassmannian cone dimensions for a partition with all parts at least 3.
The second conclusion bounds the possible number of blocks. -/
theorem fixedDim_sum (parts : List Nat) (h : ∀ b ∈ parts, 3 ≤ b) :
    (parts.map fun b => 3 * (b - 3) + 1).sum = 3 * parts.sum - 8 * parts.length ∧
      3 * parts.length ≤ parts.sum := by
  induction parts with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    obtain ⟨hs, hl⟩ := ih (fun c hc => h c (by simp [hc]))
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
    omega

theorem fixedDim_strictAnti {N k l : Nat} (hkl : k < l) (hl : 3 * l ≤ N) :
    3 * N - 8 * l < 3 * N - 8 * k := by omega

/-- The binomial coefficient (m + 1 choose 2). -/
def quadrics (m : Nat) : Nat := m * (m + 1) / 2

/-- The binomial coefficient (m + 2 choose 3). -/
def cubics (m : Nat) : Nat := m * (m + 1) * (m + 2) / 6

theorem twice_quadrics (m : Nat) : 2 * quadrics m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Nat.mul_div_cancel'
    exact ⟨quadrics m + m + 1, by grind⟩

theorem six_cubics (m : Nat) : 6 * cubics m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := twice_quadrics m.succ
    apply Nat.mul_div_cancel'
    exact ⟨cubics m + quadrics m.succ, by grind⟩

private theorem six_cubics_int (m : Nat) :
    6 * (cubics m : Int) = (m : Int) * (m + 1) * (m + 2) := by
  simpa [Int.ofNat_eq_natCast] using congrArg Int.ofNat (six_cubics m)

/-- The count of cubics allowed by k blocks and m central variables. -/
def allowed (k m : Nat) : Int :=
  (cubics m : Int) + (k : Int) * (10 + 6 * (m : Int) + 3 * (quadrics m : Int))

theorem six_allowed (k m : Nat) :
    6 * allowed k m =
      (m : Int) * (m + 1) * (m + 2) + (k : Int) * (60 + 36 * (m : Int) + 9 * m * (m + 1)) := by
  have hq : 2 * (quadrics m : Int) = (m : Int) * (m + 1) := by
    simpa [Int.ofNat_eq_natCast] using congrArg Int.ofNat (twice_quadrics m)
  have hc := six_cubics_int m
  unfold allowed
  grind

/-- The expression in eq:pg-relative-dim, with N = n + 2. -/
def relativeDim (N k : Nat) : Int :=
  (k : Int) * (3 * (N : Int) - 8) + allowed k (N - 3 * k) - (N : Int)^2

/-- Count the pure central monomials once. For each block add only monomials
that use that block. -/
theorem allowed_eq_block_sum (k m : Nat) :
    allowed k m = (cubics m : Int) + (k : Int) * ((cubics (m + 3) : Int) - cubics m) := by
  have h₁ := six_cubics_int m
  have h₂ := six_cubics_int (m + 3)
  have h₃ := six_allowed k m
  grind

/-- Arithmetic of the stabilizer, orbit and scaling terms from the proof
of eq:pg-relative-dim. Here m counts central variables. -/
theorem relativeDim_eq_quotient {N k m : Nat} (h : N = 3 * k + m) :
    ((N : Int)^2 - (8 * (k : Int) + (m : Int)^2 + 3 * k * m) + allowed k m - 1) -
      ((N : Int)^2 - 1) = relativeDim N k := by
  have hm : N - 3 * k = m := by omega
  rw [relativeDim, hm, h]
  grind

theorem relativeDim_sub_succ {N k : Nat} (h : 3 * (k + 1) ≤ N) :
    relativeDim N k - relativeDim N (k + 1) =
      3 * (3 * (k : Int) - 1) * ((N : Int) - 3 * k) + 8 := by
  have h₁ := six_allowed k (N - 3 * k)
  have h₂ := six_allowed (k + 1) (N - 3 * (k + 1))
  have h₃ : ((N - 3 * k : Nat) : Int) = (N : Int) - 3 * k := by omega
  have h₄ : ((N - 3 * (k + 1) : Nat) : Int) = (N : Int) - 3 * (k + 1) := by omega
  rw [h₃] at h₁
  rw [h₄, Int.natCast_add, Int.natCast_one] at h₂
  unfold relativeDim
  grind

/-- The relative dimension drops strictly at each admissible increase in rank. -/
theorem relativeDim_succ_lt {N k : Nat} (hk : 1 ≤ k) (h : 3 * (k + 1) ≤ N) :
    relativeDim N (k + 1) < relativeDim N k := by
  have h₁ : 0 < 3 * (3 * (k : Int) - 1) := by omega
  have h₂ : 0 < (N : Int) - 3 * k := by omega
  have hp := Int.mul_pos h₁ h₂
  have hd := relativeDim_sub_succ h
  omega

theorem relativeDim_strictAnti {N k l : Nat} (hk : 1 ≤ k) (hkl : k < l) (hl : 3 * l ≤ N) :
    relativeDim N l < relativeDim N k := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : k = l
    · subst l
      exact relativeDim_succ_lt hk hl
    · exact Int.lt_trans (relativeDim_succ_lt (by omega) hl) (ih (by omega) (by omega))

/-- The lower bound in eq:pg-codim before simplifying. -/
def codimBound (N k : Nat) : Int :=
  (cubics N : Int) - allowed k (N - 3 * k) - 3 * (k : Int) * ((N : Int) - 3)

/-- Clear the denominator after multiplying by the whole parenthesized factor. -/
theorem twice_codimBound {N k : Nat} (h : 3 * k ≤ N) :
    2 * codimBound N k =
      3 * (k : Int) * ((3 * (k : Int) - 5) * ((N : Int) - 3 * k) + 3 * k * (k - 1)) := by
  have h₁ := six_cubics_int N
  have h₂ := six_allowed k (N - 3 * k)
  have h₃ : ((N - 3 * k : Nat) : Int) = (N : Int) - 3 * k := by omega
  rw [h₃] at h₂
  unfold codimBound
  grind

theorem codimBound_pos {N k : Nat} (hk : 2 ≤ k) (h : 3 * k ≤ N) :
    0 < codimBound N k := by
  have h₁ : 0 < 3 * (k : Int) := by omega
  have h₂ : 0 ≤ (3 * (k : Int) - 5) * ((N : Int) - 3 * k) :=
    Int.mul_nonneg (by omega) (by omega)
  have h₃ : 0 < 3 * (k : Int) * (k - 1) := Int.mul_pos h₁ (by omega)
  have h₄ : 0 < 2 * codimBound N k := by
    rw [twice_codimBound h]
    exact Int.mul_pos h₁ (by omega)
  omega

end NcCubic.FermatDimensions
