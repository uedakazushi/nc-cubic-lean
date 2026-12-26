/- Replacing the last cubic by F is a determinant-one row operation.
On tangent inputs plus a normal lift z this removes precisely dF(z). -/
module
public import NcCubic.PaperLogIndices

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open Matrix BlockRank MvPolynomial
variable {k m : ℕ}

theorem differential_system_sum {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (x v : Space (k+1) m) :
    differential F x v = (∑ s : Fin k, differential (part f s.castSucc) x v) +
      differential (part f (Fin.last k)) x v := by
  rw [← Fin.sum_univ_castSucc (fun s => differential (part f s) x v),hsum]
  simp only [differential_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

def addFactors (k m : ℕ) : Matrix (Base k m ⊕ Unit) (Base k m ⊕ Unit) ℂ :=
  Matrix.fromBlocks 1 0
    (Matrix.of fun _ i => Sum.elim (fun _ => 0) (fun _ => 1) i) 1

theorem det_addFactors (k m : ℕ) : (addFactors k m).det = 1 := by simp [addFactors]

def factorsMatrix (f : Potentials (k+1) m) (x : Space (k+1) m)
    (w : Base k m ⊕ Unit → Space (k+1) m) :
    Matrix (Base k m ⊕ Unit) (Base k m ⊕ Unit) ℂ :=
  Matrix.of fun i j => differential (system f (lastBlock k m i)) x (w j)

theorem addFactors_inl (f : Potentials (k+1) m) (x : Space (k+1) m)
    (w : Base k m ⊕ Unit → Space (k+1) m) (i : Base k m) (j : Base k m ⊕ Unit) :
    (addFactors k m * factorsMatrix f x w) (.inl i) j =
      differential (truncated f i) x (w j) := by
  simp [addFactors,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,
    factorsMatrix,truncated_eq]

theorem addFactors_inr {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (x : Space (k+1) m)
    (w : Base k m ⊕ Unit → Space (k+1) m) (j : Base k m ⊕ Unit) :
    (addFactors k m * factorsMatrix f x w) (.inr ()) j = differential F x (w j) := by
  rw [differential_system_sum hsum]
  simp [addFactors,Matrix.mul_apply,Fintype.sum_sum_type,
    factorsMatrix,system]

def appendNormal (v : Base k m → Space (k+1) m) (z : Space (k+1) m) :
    Base (k+1) m → Space (k+1) m :=
  Sum.elim v (fun _ => z) ∘ (lastBlock k m).symm

theorem dWedge_normal {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (x : Space (k+1) m)
    (v : Base k m → Space (k+1) m) (z : Space (k+1) m)
    (hv : ∀ i, differential F x (v i) = 0) :
    dWedge (system f) x (appendNormal v z) =
      dWedge (truncated f) x v * differential F x z := by
  let w : Base k m ⊕ Unit → Space (k+1) m := Sum.elim v (fun _ => z)
  let M := factorsMatrix f x w
  let B : Matrix (Base k m) Unit ℂ := Matrix.of fun i _ => differential (truncated f i) x z
  let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ => differential F x z
  have hd : addFactors k m * M = Matrix.fromBlocks
      (Matrix.of fun i j => differential (truncated f i) x (v j)) B 0 D := by
    ext i j
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
      simp [M,addFactors_inl,addFactors_inr hsum,w,B,D,hv]
  rw [appendNormal, ← dWedge_reindex, dWedge_apply, dWedge_apply]
  change M.det = _
  rw [← one_mul M.det, ← det_addFactors k m, ← Matrix.det_mul, hd,
    Matrix.det_fromBlocks_zero₂₁]
  simp [D]

end NcCubic.Paper.Log
