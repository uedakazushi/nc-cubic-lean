/- At every point of either coordinate curve one may eliminate a
second coordinate in the same block. This works over arbitrary fields
above the complex numbers and with every choice of nonzero coordinate. -/
module

public import NcCubic.PaperEllipticCurves
public import NcCubic.NormalCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial JacobianBlocks BlockRank
open Degeneracy (coords values radial)
open DegeneracySupport (off_of_critical)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

def bracket (g : Forms) (i j : Coord) : S := blockBracket (potentials g) (X i) (X j)

theorem bracket_skew (g : Forms) (i j : Coord) :
    bracket g i j = -bracket g j i := by
  unfold bracket blockBracket
  apply sum_skew

theorem bracket_self (g : Forms) (i : Coord) : bracket g i i = 0 := by
  unfold bracket blockBracket sumBracket
  exact Finset.sum_eq_zero fun _ _ => Jacobian.self _ _ _ _ _

theorem bracket_cross (g : Forms) {s t : Fin 2} (hst : s ≠ t) (a b : Fin 3) :
    bracket g (slot s a) (slot t b) = 0 := cross_zero _ _ _ hst _ _

theorem bracket_entry (g : Forms) (s : Fin 2) {a w b : Fin 3}
    (ha : a ≠ b) (hw : w ≠ a) (hb : w ≠ b) :
    bracket g (slot s a) (slot s w) = pderiv (slot s b) (equation g) ∨
    bracket g (slot s a) (slot s w) = -pderiv (slot s b) (equation g) := by
  have h (j) : pderiv (slot s j) (equation g) =
      pderiv (slot s j) (part (potentials g) s) := pderiv_block_sum _ s j
  rw [h]
  have hc := coordinateIdentities (potentials g)
  fin_cases a <;> fin_cases w <;> fin_cases b <;> first
    | exact (ha rfl).elim
    | exact (hw rfl).elim
    | exact (hb rfl).elim
    | exact Or.inl (hc.1 s)
    | exact Or.inl (hc.2.1 s)
    | exact Or.inl (hc.2.2.1 s)
    | (right; rw [bracket_skew]; exact congrArg Neg.neg (hc.1 s))
    | (right; rw [bracket_skew]; exact congrArg Neg.neg (hc.2.1 s))
    | (right; rw [bracket_skew]; exact congrArg Neg.neg (hc.2.2.1 s))

variable {g : Forms} (hg : ResidualZero.FixedSmooth g) {R : Type} [Field R] (φ : S →+* R)

include hg in
theorem eliminate {s : Fin 2} {a : Fin 3} (ha : φ (X (slot s a)) = 1)
    (he : φ (term g s) = 0) :
    ∃ b, a ≠ b ∧ φ (pderiv (slot s b) (equation g)) ≠ 0 := by
  by_contra! hall
  apply one_ne_zero (α := R)
  rw [← ha]
  apply off_of_critical (planes hg) φ (center_zero φ) s _ a
  intro i
  by_cases hi : a = i
  · subst i
    have hr := radial_term hg φ s
    rw [he,mul_zero,radial,Finset.sum_eq_single a] at hr
    · change φ (X (slot s a)) * _ = 0 at hr
      rwa [ha,one_mul] at hr
    · intro j _ hj
      exact mul_eq_zero_of_right _ (hall j hj.symm)
    · simp
  · exact hall i hi

/-- In the chart X_a=1, eliminate b and retain w from the active
block, and all three variables in the opposite block. -/
structure Frame (g : Forms) (φ : S →+* R) (s t : Fin 2) (a w b : Fin 3) : Prop where
  different : s ≠ t
  ab : a ≠ b
  wa : w ≠ a
  wb : w ≠ b
  chart : φ (X (slot s a)) = 1
  onX : φ (equation g) = 0
  off : ∀ i, φ (X (slot t i)) = 0
  implicit : φ (pderiv (slot s b) (equation g)) ≠ 0
  unit : φ (bracket g (slot s a) (slot s w)) ≠ 0

theorem frame (s : Fin 2) (u : Coord) (hu : φ (X u) = 1)
    (he : (axis hg s).toIdeal ≤ RingHom.ker φ) :
    ∃ t a w b, u = slot s a ∧ Frame g φ s t a w b := by
  rw [axis_iff] at he
  rcases u with ⟨r,a⟩ | i
  · have hrs : r = s := by
      by_contra hn
      exact zero_ne_one ((he.2 r hn a).symm.trans hu)
    subst r
    obtain ⟨t,ht⟩ := exists_ne s
    obtain ⟨b,hab,hb⟩ := eliminate hg φ (s := s) (a := a) hu he.1
    obtain ⟨w,hw,hw'⟩ : ∃ w, w ≠ a ∧ w ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    refine ⟨t,a,w,b,rfl,ht.symm,hab,hw,hw',hu,?_,he.2 t ht,hb,?_⟩
    · rw [equation_eq,map_add]
      have hz : ∀ r, φ (term g r) = 0 := by
        intro r
        by_cases hr : r = s
        · exact hr.symm ▸ he.1
        rw [← term_eq]
        exact DegeneracySupport.vanish_block φ _ ((planes hg).1 r) (by decide)
          (center_zero φ) r (he.2 r hr)
      rw [hz,hz,add_zero]
    · rcases bracket_entry g s hab hw hw' with e|e
      · rwa [e]
      · rwa [e,map_neg,neg_ne_zero]
  · exact Fin.elim0 i

end NcCubic.Paper.Split
