/- Finite-order splitting on a cubic cone, by a dimension estimate
and polynomial factorization. The argument uses no Picard
triviality or formal-algebraization theorem. -/
module
public import NcCubic.PolarDepthMany
public import NcCubic.PolarDepthRank
public import NcCubic.PolarFactorChoice
public import NcCubic.PolarFactorRemove

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open Family MvPolynomial
variable {N : ℕ}

theorem Atlas.splits {F : Equation N ℂ} {ι : Type} [Fintype ι] (D : Atlas F ι) :
    Splits F D.A := by
  let h := D.d + 12 * D.loss + 1
  let n := 2*h + D.d
  have hb : 4*(n*D.loss) < h*h := by
    have he : n ≤ 3*h := by unfold n h; omega
    calc
      _ ≤ 4*((3*h)*D.loss) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ = h*(12*D.loss) := by ring
      _ < h*h := Nat.mul_lt_mul_of_pos_left (by unfold h; omega) (by unfold h; omega)
  obtain ⟨L,hL⟩ := Stage.approximants D n h
  obtain ⟨p,hp,hr⟩ := choosePair F D.ge h (n*D.loss) _ hb hL
  obtain ⟨B,hB,he⟩ := L.ranked p hp (by unfold n; omega)
  exact remove F D.ge p D.A B hr hB he

/-- A homogeneous matrix whose two-by-two minors vanish modulo F
and whose diagonal has no common projective zero on F admits a
rank-one factorization over the homogeneous coordinate ring. -/
theorem split (F : Equation N ℂ) (hN : 5 ≤ N) {ι : Type} [Fintype ι]
    (d : ℕ) (A : ι → ι → S N) (hd : 0 < d) (hm : ∀ i j, (A i j).IsHomogeneous d)
    (hr : RankOne (fun i j => Q F (A i j)))
    (hb : vertex F ≤ (entries (fun i => Q F (A i i))).radical) :
    Splits F A := by
  let D : Atlas F ι := ⟨hN,d,hd,A,hm,hr,fun _ hx => hb (point_le F hx)⟩
  exact D.splits

end NcCubic.Paper.Polar.Formal
