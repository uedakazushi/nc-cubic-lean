/- Effective Čech patching with equal powers of the projective
coordinates. Three different indices suffice and the base may have
nilpotents. -/
module
public import NcCubic.PaperFamilyUnshift
public import NcCubic.Geometry.HomogeneousDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A]

theorem two_numerators (F : Equation N A) (i j k : Fin N)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (m : ℕ) (f : Fin N → Form N A)
    (hf : ∀ a b, F.form ∣ X b ^ m * f a - X a ^ m * f b) :
    ∃ g : Form N A, F.form ∣ f i - X i ^ m * g ∧ F.form ∣ f j - X j ^ m * g := by
  obtain ⟨u,hu⟩ := hf i j
  obtain ⟨v,hv⟩ := hf i k
  obtain ⟨w,hw⟩ := hf j k
  have he : X k ^ m * u = X j ^ m * v - X i ^ m * w := by
    apply F.mul_injective (Nat.zero_lt_of_lt i.isLt)
    dsimp only
    linear_combination -(X k ^ m)*hu + (X j ^ m)*hv - (X i ^ m)*hw
  have hh := congrArg (unshift k m) he
  rw [unshift_pow,map_sub,unshift_other hkj,unshift_other hki] at hh
  let a := f i - F.form * unshift k m v
  let b := f j - F.form * unshift k m w
  have hab : X j ^ m * a = X i ^ m * b := by
    dsimp only [a,b]
    linear_combination hu + F.form * hh
  have hb := congrArg (unshift i m) hab
  rw [unshift_other hij,unshift_pow] at hb
  have ha : a = X i ^ m * unshift i m a := by
    apply coordinate_cancel j m
    rw [hab,mul_left_comm (X j ^ m),hb]
  refine ⟨unshift i m a,⟨unshift k m v,?_⟩,⟨unshift k m w,?_⟩⟩
  · rw [←ha]
    simp [a]
  · rw [hb]
    simp [b]

theorem glue_numerators (F : Equation N A) (hN : 3 ≤ N)
    (m : ℕ) (f : Fin N → Form N A)
    (hf : ∀ a b, F.form ∣ X b ^ m * f a - X a ^ m * f b) :
    ∃ g : Form N A, ∀ l, F.form ∣ f l - X l ^ m * g := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let k : Fin N := ⟨2,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨g,hi,hj⟩ := two_numerators F i j k hij (by simp [k,i]) (by simp [k,j]) m f hf
  refine ⟨g,fun l => ?_⟩
  have aux (a : Fin N) (ha : F.form ∣ f a - X a ^ m * g) :
      F.form ∣ X a ^ m * (f l - X l ^ m * g) := by
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hf l a
    refine ⟨v + X l ^ m * u,?_⟩
    linear_combination hv + X l ^ m * hu
  exact divisibility_saturation F i j hij _ _ _ (aux i hi) (aux j hj)

theorem homogeneous_glue (F : Equation N A) (hN : 3 ≤ N) (m d : ℕ)
    (hd : 3 ≤ d) (f : Fin N → Form N A)
    (hdegree : ∀ i, (f i).IsHomogeneous (m+d))
    (hf : ∀ a b, F.form ∣ X b ^ m * f a - X a ^ m * f b) :
    ∃ g : Form N A, g.IsHomogeneous d ∧ ∀ l, F.form ∣ f l - X l ^ m * g := by
  obtain ⟨g,hg⟩ := glue_numerators F hN m f hf
  refine ⟨homogeneousComponent d g,homogeneousComponent_isHomogeneous _ _,fun l => ?_⟩
  obtain ⟨v,hv⟩ := hg l
  refine ⟨homogeneousComponent (m+d-3) v,?_⟩
  have hx : (X l ^ m : Form N A).IsHomogeneous m := by
    simpa using (isHomogeneous_X A l).pow m
  have he := congrArg (homogeneousComponent (m+d)) hv
  rw [map_sub, homogeneousComponent_eq_self (hdegree l),
    Geometry.homogeneousComponent_mul_homogeneous_left g hx] at he
  rw [he,← Geometry.homogeneousComponent_mul_homogeneous_left _ F.homogeneous,
    show 3 + (m+d-3) = m+d by omega]

end NcCubic.Paper.Family
