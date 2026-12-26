/- Integer coordinates for the linearization (ne:M) in A-v66. -/
module

public import NcCubic.PaperSmooth

@[expose] public section

namespace NcCubic.Paper.Nonelliptic
open Kind

abbrev Index := Fin 7
abbrev Triple := Index × Index × Index
abbrev Col := Fin 35
abbrev Row := Col × Index × Index

/-- The thirty-five increasing triples in lexicographic order. -/
def triple : Col → Triple :=
  ![(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4),
    (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6),
    (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5),
    (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6),
    (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]

theorem triple_sorted : ∀ c, (triple c).1 < (triple c).2.1 ∧
    (triple c).2.1 < (triple c).2.2 := by decide

/-- Base-7 encoding of a triple, for comparisons in lexicographic order. -/
def code (t : Triple) : ℕ := (t.1.val * 7 + t.2.1.val) * 7 + t.2.2.val

theorem triple_mono : StrictMono (code ∘ triple) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

theorem triple_injective : Function.Injective triple :=
  fun _ _ h => triple_mono.injective (congrArg code h)

theorem triple_surjective : ∀ i j k : Index, i < j → j < k →
    ∃ c : Col, triple c = (i,j,k) := by decide

def delta (i j : Index) : ℤ := if i = j then 1 else 0

/-- The derivative in r of the product of coordinate functions i,j,
evaluated at the ℓ-th coordinate point. -/
def quad (r ℓ i j : Index) : ℤ := delta r i * delta ℓ j + delta ℓ i * delta r j

/-- Components of the third derivative tensor, obtained from the seven
quadratic first partials. -/
def third (ε : Kind) (b r ℓ : Index) : ℤ :=
  let q := quad r ℓ
  ![(match ε with | node => q 1 2 | cusp => q 2 2) + 2 * q 6 0,
    (match ε with | node => q 0 2 + 3 * q 1 1 | cusp => 3 * q 1 1),
    (match ε with | node => q 0 1 + 3 * q 2 2 | cusp => 2 * q 0 2),
    3 * q 3 3 + 2 * q 6 3,
    3 * q 4 4 + 2 * q 6 4,
    3 * q 5 5 + 2 * q 6 5,
    q 0 0 + q 3 3 + q 4 4 + q 5 5 + 3 * q 6 6] b

/-- Given a pair i,j and an increasing triple t, the omitted index and
sign of the completion in the alternating coefficient of t. The dummy
index in the zero case is immaterial. -/
def complete (t : Triple) (i j : Index) : Index × ℤ :=
  if i = t.1 then
    if j = t.2.1 then (t.2.2, 1) else if j = t.2.2 then (t.2.1, -1) else (0, 0)
  else if i = t.2.1 then
    if j = t.2.2 then (t.1, 1) else if j = t.1 then (t.2.2, -1) else (0, 0)
  else if i = t.2.2 then
    if j = t.1 then (t.2.1, 1) else if j = t.2.1 then (t.1, -1) else (0, 0)
  else (0, 0)

/-- At P₀ = e₀₁₂ + e₃₄₅, at most one summand contributes to each pair. -/
def base (i j : Index) : Index × ℤ :=
  if i.val < 3 then complete (0,1,2) i j else complete (3,4,5) i j

/-- The two finite sums in a term of (ne:M) collapse to at most one
nonzero term. The minus sign exchanges r with α. -/
def term (ε : Kind) (ℓ : Index) (x y : Index × ℤ) : ℤ :=
  if x.2 = 0 then 0 else if y.2 = 0 then 0 else -x.2 * y.2 * third ε y.1 x.1 ℓ

def cyclic (ε : Kind) (t : Triple) (i j k a ℓ : Index) : ℤ :=
  term ε ℓ (complete t i a) (base j k) + term ε ℓ (base i a) (complete t j k)

/-- The integer matrix, with all rows retained including zero rows. -/
def matrix (ε : Kind) : Matrix Row Col ℤ := fun row col =>
  let t := triple col
  let (i,j,k) := triple row.1
  let (a,ℓ) := row.2
  cyclic ε t i j k a ℓ + cyclic ε t j k i a ℓ + cyclic ε t k i j a ℓ

abbrev Slot := Fin 33

/-- All columns except 012 and 345 in their given order. -/
def selectCol (j : Slot) : Col :=
  if h : j.val < 30 then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by omega⟩

theorem selectCol_exact : ∀ t : Col, (∃ j, selectCol j = t) ↔ t ≠ 0 ∧ t ≠ 31 := by
  decide

theorem selectCol_mono : StrictMono selectCol := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

/-- The specified witness rows. First coordinate indexes the increasing
triples in `triple`. Verified by the determinant proof, independently
of the external row-reduction program. -/
def selectRow (ε : Kind) : Slot → Row :=
  match ε with
  | node =>
    ![(0,3,0), (0,4,0), (0,5,0), (1,4,0), (1,4,1), (1,4,2),
      (1,4,5), (1,4,6), (1,5,0), (1,5,1), (1,5,2), (1,5,4),
      (1,6,0), (1,6,2), (2,5,0), (2,5,1), (2,5,2), (2,5,3),
      (2,6,0), (2,6,2), (3,6,0), (3,6,2), (5,4,5), (5,4,6),
      (5,5,4), (6,5,3), (15,4,0), (15,4,5), (15,4,6), (15,5,0),
      (15,5,4), (16,5,0), (16,5,3)]
  | cusp =>
    ![(0,3,0), (0,4,0), (0,5,0), (1,4,0), (1,4,2), (1,4,5),
      (1,4,6), (1,5,0), (1,5,2), (1,5,4), (1,6,0), (2,5,0),
      (2,5,2), (2,5,3), (2,6,0), (3,6,0), (5,4,1), (5,4,5),
      (5,4,6), (5,5,1), (5,5,4), (5,6,1), (6,5,1), (6,5,3),
      (6,6,1), (7,6,1), (15,4,0), (15,4,5), (15,4,6), (15,5,0),
      (15,5,4), (16,5,0), (16,5,3)]

def rowCode (r : Row) : ℕ := (r.1.val * 7 + r.2.1.val) * 7 + r.2.2.val

theorem selectRow_mono (ε : Kind) : StrictMono (rowCode ∘ selectRow ε) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  cases ε <;> decide

theorem selectRow_injective (ε : Kind) : Function.Injective (selectRow ε) :=
  fun _ _ h => (selectRow_mono ε).injective (congrArg rowCode h)

def minor (ε : Kind) : Matrix Slot Slot ℤ :=
  (matrix ε).submatrix (selectRow ε) selectCol

end NcCubic.Paper.Nonelliptic
