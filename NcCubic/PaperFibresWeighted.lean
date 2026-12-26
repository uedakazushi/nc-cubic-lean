/- The complex points of the weighted projective base. We construct the
orbit quotient explicitly, and descend tuples of homogeneous polynomials of
the prescribed weights as partially defined maps on projective space. -/
module
public import NcCubic.PaperLogIndices
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial
variable {k m K M : ℕ}

abbrev Values (k m : ℕ) := Base k m → ℂ

def scale (a : ℂ) (z : Values k m) : Values k m := fun i => a ^ weight i * z i

@[simp] theorem scale_one (z : Values k m) : scale 1 z = z := by ext i; simp [scale]
@[simp] theorem scale_zero (a : ℂ) : scale a (0 : Values k m) = 0 := by ext i; simp [scale]

theorem scale_scale (a b : ℂ) (z : Values k m) :
    scale a (scale b z) = scale (a*b) z := by ext i; simp [scale,mul_pow,mul_assoc]

theorem scale_ne_zero {a : ℂ} (ha : a ≠ 0) {z : Values k m} (hz : z ≠ 0) :
    scale a z ≠ 0 := by
  intro h
  have he := congrArg (scale a⁻¹) h
  rw [scale_scale,inv_mul_cancel₀ ha,scale_one,scale_zero] at he
  exact hz he

def weightedSetoid (k m : ℕ) : Setoid { z : Values k m // z ≠ 0 } where
  r x y := ∃ a : ℂ, a ≠ 0 ∧ scale a y.val = x.val
  iseqv := by
    refine ⟨fun x => ⟨1,one_ne_zero,scale_one x.val⟩,?_,?_⟩
    · rintro x y ⟨a,ha,h⟩
      exact ⟨a⁻¹,inv_ne_zero ha,by rw [← h,scale_scale,inv_mul_cancel₀ ha,scale_one]⟩
    · rintro x y z ⟨a,ha,h⟩ ⟨b,hb,h'⟩
      exact ⟨a*b,mul_ne_zero ha hb,by rw [← scale_scale,h',h]⟩

/-- Weighted projective space with m weight-one and k weight-three
coordinates over ℂ, in its orbit presentation. -/
def WeightedSpace (k m : ℕ) := Quotient (weightedSetoid k m)

def point (z : Values k m) (hz : z ≠ 0) : WeightedSpace k m :=
  Quotient.mk (weightedSetoid k m) ⟨z,hz⟩

theorem point_eq {z w : Values k m} (hz : z ≠ 0) (hw : w ≠ 0) :
    point z hz = point w hw ↔ ∃ a : ℂ, a ≠ 0 ∧ scale a w = z :=
  Quotient.eq

@[elab_as_elim] theorem point_induction {P : WeightedSpace k m → Prop}
    (h : ∀ z hz, P (point z hz)) : ∀ p, P p :=
  Quotient.ind fun z => h z.1 z.2

def partialPoint (z : Values k m) : Option (WeightedSpace k m) := by
  classical
  exact if hz : z = 0 then none else some (point z hz)

@[simp] theorem partialPoint_zero : partialPoint (0 : Values k m) = none := by
  simp [partialPoint]

theorem partialPoint_of_ne {z : Values k m} (hz : z ≠ 0) :
    partialPoint z = some (point z hz) := by simp [partialPoint,hz]

theorem partialPoint_eq_none {z : Values k m} : partialPoint z = none ↔ z = 0 := by
  by_cases h : z = 0 <;> simp [partialPoint,h]

theorem partialPoint_scale {a : ℂ} (ha : a ≠ 0) (z : Values k m) :
    partialPoint (scale a z) = partialPoint z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [partialPoint_of_ne (scale_ne_zero ha hz),partialPoint_of_ne hz]
  exact congrArg some ((point_eq _ _).mpr ⟨a,ha,rfl⟩)

def values (p : Base k m → Poly K M) (x : Space K M) : Values k m := fun i => eval x (p i)

def Graded (p : Base k m → Poly K M) : Prop := ∀ i, (p i).IsHomogeneous (weight i)

theorem Graded.scale {p : Base k m → Poly K M} (hp : Graded p) (a : ℂ) (x : Space K M) :
    values p (a • x) = Fibres.scale a (values p x) :=
  funext fun i => homogeneous_eval (hp i) a x

/-- The rational map given by homogeneous coordinates of weights 1 and 3.
It is undefined precisely at the simultaneous zero set. -/
def projectiveMap (p : Base k m → Poly K M) (hp : Graded p) :
    Projectivization ℂ (Space K M) → Option (WeightedSpace k m) :=
  Projectivization.lift (fun x => partialPoint (values p x.val)) fun x y a h => by
    have ha : a ≠ 0 := fun hz => x.property (by rw [h,hz,zero_smul])
    rw [h,hp.scale,partialPoint_scale ha]

theorem projectiveMap_mk (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (hx : x ≠ 0) :
    projectiveMap p hp (Projectivization.mk ℂ x hx) = partialPoint (values p x) := rfl

theorem projectiveMap_indeterminacy (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (hx : x ≠ 0) :
    projectiveMap p hp (Projectivization.mk ℂ x hx) = none ↔ ∀ i, eval x (p i) = 0 := by
  rw [projectiveMap_mk,partialPoint_eq_none]
  exact funext_iff

end NcCubic.Paper.Fibres
