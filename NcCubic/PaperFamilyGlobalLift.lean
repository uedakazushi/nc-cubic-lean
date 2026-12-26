/- Every compatible chartwise skew biderivation has a homogeneous cubic
array, unique modulo the equation, on the original affine base. -/
module
public import NcCubic.PaperFamilyAlternate
public import NcCubic.PaperFamilyBivector

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A : Type*} [CommRing A] {F : Equation N A}

def Encodes (T : TripleForm N A) (B : Bivector F) : Prop :=
  ∀ i a b c, F.chart i (T a b c) = (B.bracket i).output a b c

theorem Encodes.entry {T : TripleForm N A} {B : Bivector F} (h : Encodes T B)
    (i a b : Fin N) : F.chart i (T i a b) = (B.bracket i).entry a b := by
  rw [h i i a b,Biderivation.output_self]

theorem Encodes.readout (hN : 2 ≤ N) {T : TripleForm N A} {B : Bivector F}
    (he : Encodes T B) (ha : Alternating T)
    (hd : ∀ a b c, (T a b c).IsHomogeneous 3) : Readout F.form T := by
  refine ⟨ha,hd,?_,?_⟩
  · intro a b c d
    have hw : (eulerWedge3 T a b c d).IsHomogeneous 4 :=
      ((((isHomogeneous_X A a).mul (hd b c d)).sub
        ((isHomogeneous_X A b).mul (hd a c d))).add
        ((isHomogeneous_X A c).mul (hd a b d))).sub
        ((isHomogeneous_X A d).mul (hd a b c))
    rw [F.dvd_iff_chart hN hw]
    intro i
    simp only [eulerWedge3,map_sub,map_add,map_mul,he i]
    rw [(B.bracket i).output_wedge]
    abel
  · intro a b
    have hg : (gradientContract3 F.form T a b).IsHomogeneous 5 :=
      IsHomogeneous.sum _ _ _ fun k _ => F.homogeneous.pderiv.mul (hd k a b)
    rw [F.dvd_iff_chart hN hg]
    intro i
    simp only [gradientContract3,map_sum,map_mul,he i]
    exact (B.bracket i).output_tangent a b

theorem Bivector.lift [Algebra ℂ A] (B : Bivector F) (hN : 3 ≤ N) :
    ∃ T : TripleForm N A, Readout F.form T ∧ Encodes T B := by
  choose S hd he using fun a b c => F.section_surjective hN 3 (by decide) _ (B.glues a b c)
  obtain ⟨u,hu⟩ := (nat_unit (A := A) 6 (by decide)).exists_left_inv
  have hu' : u * 6 = 1 := by simpa only [Nat.cast_ofNat] using hu
  have h : Encodes (alternate u S) B := fun i =>
    alternate_eq u hu' S (F.chart i) _ (B.bracket i).output_alternating
      (fun a b c => he a b c i)
  exact ⟨_,h.readout (by omega) (alternate_alternating u S) (alternate_degree u S hd),h⟩

theorem Encodes.ext {T : TripleForm N A} {B D : Bivector F}
    (h : Encodes T B) (h' : Encodes T D) : B = D :=
  Bivector.ext fun i a b => (h.entry i a b).symm.trans (h'.entry i a b)

end NcCubic.Paper.Family
