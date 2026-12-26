/- Existence of restrictions to every étale affine refinement. -/
module
public import NcCubic.PaperAutEtale
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Restriction
open Family MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {N : ℕ} {A R : Type} [CommRing A] [CommRing R] {F : Equation N A} {i : Fin N}

theorem exists_of_etale (B : Biderivation F i)
    [Algebra (F.Chart i) R] [Algebra.FormallyEtale (F.Chart i) R] :
    Nonempty (Restriction B (algebraMap (F.Chart i) R)) := by
  let s := algebraMap (F.Chart i) R
  choose k hka hkm hks using fun p : F.Chart i =>
    extend (fun q => s (B.op p q))
      (by intros; rw [B.add_right,map_add])
      (by intros; rw [B.leibniz_right,map_add,map_mul,map_mul])
  have hka' (p q : F.Chart i) (z : R) : k (p+q) z = k p z + k q z := by
    apply sub_eq_zero.mp
    apply vanish (F.Chart i) (fun y => k (p+q) y - (k p y + k q y)) _ _ _ z
    · intros; simp only [hka]; ring
    · intros; simp only [hkm]; ring
    · intro a; rw [hks,hks,hks,B.add,map_add,sub_self]
  have hkm' (p q : F.Chart i) (z : R) :
      k (p*q) z = s p * k q z + s q * k p z := by
    apply sub_eq_zero.mp
    apply vanish (F.Chart i) (fun y => k (p*q) y - (s p * k q y + s q * k p y)) _ _ _ z
    · intros; simp only [hka]; ring
    · intros; simp only [hkm]; ring
    · intro a; rw [hks,hks,hks,B.leibniz,map_add,map_mul,map_mul,sub_self]
  choose D hDa hDm hDs using fun z : R =>
    extend (fun p => k p z) (fun p q => hka' p q z) (fun p q => hkm' p q z)
  have hDa' (x y z : R) : D (y+z) x = D y x + D z x := by
    apply sub_eq_zero.mp
    apply vanish (F.Chart i) (fun t => D (y+z) t - (D y t + D z t)) _ _ _ x
    · intros; simp only [hDa]; ring
    · intros; simp only [hDm]; ring
    · intro a; rw [hDs,hDs,hDs,hka,sub_self]
  have hDm' (x y z : R) : D (y*z) x = y * D z x + z * D y x := by
    apply sub_eq_zero.mp
    apply vanish (F.Chart i) (fun t => D (y*z) t - (y * D z t + z * D y t)) _ _ _ x
    · intros; simp only [hDa]; ring
    · intros; simp only [hDm]; ring
    · intro a; rw [hDs,hDs,hDs,hkm,sub_self]
  refine ⟨⟨fun x y => D y x,?_,fun x y z => hDa z x y,fun x y z => hDm z x y,?_,?_⟩⟩
  · intro x y
    apply eq_neg_of_add_eq_zero_left
    apply vanish (F.Chart i) (fun t => D x t + D t x) _ _ _ y
    · intros; simp only [hDa,hDa']; ring
    · intros; simp only [hDm,hDm']; ring
    · intro p
      apply vanish (F.Chart i) (fun t => D t (s p) + D (s p) t) _ _ _ x
      · intros; simp only [hDa,hDa']; ring
      · intros; simp only [hDm,hDm']; ring
      · intro q; dsimp only [s]; rw [hDs,hDs,hks,hks,B.skew,map_neg,neg_add_cancel]
  · intro a z
    rw [hDs]
    apply vanish (F.Chart i) (k (F.chart i (C a))) (hka _) (hkm _) _ z
    intro p
    rw [hks,B.const,map_zero]
  · intro p q
    rw [hDs,hks]

end NcCubic.Paper.SchemeAut.Restriction
