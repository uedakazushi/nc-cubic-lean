/- Affine coordinates on the weighted-projective base where the first
weight divides all the others. This includes both charts used in A-v66. -/
module
public import NcCubic.PaperFibresBase
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial
variable {k m K M : ℕ} {I : Type}

structure Chart (k m : ℕ) (I : Type) where
  e : Unit ⊕ I ≃ Base k m
  w : ℕ
  d : I → ℕ
  pos : 0 < w
  first : weight (e (.inl ())) = w
  rest : ∀ i, weight (e (.inr i)) = w * d i

def withCenter (k m : ℕ) : Chart k (m+1) (Base k m) where
  e := firstCenter k m
  w := 1
  d := weight
  pos := by decide
  first := rfl
  rest := by rintro (i|s) <;> rfl

def withoutCenter (k : ℕ) : Chart (k+1) 0 (Fin k) where
  e := firstBlock k
  w := 3
  d := fun _ => 1
  pos := by decide
  first := rfl
  rest := fun _ => rfl

namespace Chart
variable (C : Chart k m I)

def pivot := C.e (.inl ())
def slot (i : I) := C.e (.inr i)

theorem weight_pivot : weight C.pivot = C.w := C.first
theorem weight_slot (i : I) : weight (C.slot i) = C.w * C.d i := C.rest i

def ratios (z : Values k m) : I → ℂ := fun i => z (C.slot i) / z C.pivot ^ C.d i

def sectionValues (y : I → ℂ) : Values k m := cons 1 y ∘ C.e.symm

@[simp] theorem sectionValues_pivot (y : I → ℂ) :
    C.sectionValues y C.pivot = 1 := by simp [sectionValues,pivot]

@[simp] theorem sectionValues_slot (y : I → ℂ) (i : I) :
    C.sectionValues y (C.slot i) = y i := by simp [sectionValues,slot]

theorem sectionValues_ne (y : I → ℂ) : C.sectionValues y ≠ 0 := by
  intro h
  have he := C.sectionValues_pivot y
  rw [h] at he
  exact zero_ne_one he

def inclusion (y : I → ℂ) := point _ (C.sectionValues_ne y)

theorem ratios_scale {a : ℂ} (ha : a ≠ 0) (z : Values k m) :
    C.ratios (scale a z) = C.ratios z := by
  ext i
  simp only [ratios,scale,C.weight_pivot,C.weight_slot,pow_mul,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ha))

theorem ratios_sectionValues (y : I → ℂ) : C.ratios (C.sectionValues y) = y := by
  ext i
  simp [ratios]

theorem inclusion_injective : Function.Injective C.inclusion := by
  intro y z h
  obtain ⟨a,ha,he⟩ := (point_eq (C.sectionValues_ne y) (C.sectionValues_ne z)).mp h
  exact (C.ratios_sectionValues y).symm.trans ((congrArg C.ratios he.symm).trans
    ((C.ratios_scale ha _).trans (C.ratios_sectionValues z)))

theorem inclusion_ratios {z : Values k m} (h : z C.pivot ≠ 0) (hz : z ≠ 0) :
    C.inclusion (C.ratios z) = point z hz := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z C.pivot) C.pos
  have hn : a ≠ 0 := fun h0 => h (by rw [← ha,h0,zero_pow C.pos.ne'])
  symm
  refine (point_eq hz (C.sectionValues_ne _)).mpr ⟨a,hn,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := C.e.surjective j
  rcases i with ⟨⟩|i
  · change a ^ weight C.pivot * C.sectionValues _ C.pivot = _
    rw [C.sectionValues_pivot,C.weight_pivot,mul_one,ha]
    rfl
  · change a ^ weight (C.slot i) * C.sectionValues _ (C.slot i) = _
    rw [C.sectionValues_slot,C.weight_slot,pow_mul,ha,ratios]
    exact mul_div_cancel₀ _ (pow_ne_zero _ h)

theorem inclusion_range (z : Values k m) (hz : z ≠ 0) :
    point z hz ∈ Set.range C.inclusion ↔ z C.pivot ≠ 0 := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,he⟩ := (point_eq hz (C.sectionValues_ne y)).mp hy.symm
    rw [← he,scale, C.sectionValues_pivot,mul_one]
    exact pow_ne_zero _ ha
  · intro h
    exact ⟨_,C.inclusion_ratios h hz⟩

def affine (p : Base k m → Poly K M) (x : Space K M) := C.ratios (values p x)

theorem affine_apply (p : Base k m → Poly K M) (x : Space K M) (i : I) :
    C.affine p x i = eval x (p (C.slot i)) / eval x (p C.pivot) ^ C.d i := rfl

theorem affine_smul {p : Base k m → Poly K M} (hp : Graded p)
    {a : ℂ} (ha : a ≠ 0) (x : Space K M) :
    C.affine p (a • x) = C.affine p x := by
  rw [affine,hp.scale,C.ratios_scale ha]
  rfl

theorem projectiveMap_eq {p : Base k m → Poly K M} (hp : Graded p)
    (x : Space K M) (hx : x ≠ 0) (h : eval x (p C.pivot) ≠ 0) :
    projectiveMap p hp (Projectivization.mk ℂ x hx) =
      some (C.inclusion (C.affine p x)) := by
  have hn : values p x ≠ 0 := fun he => h (congrFun he C.pivot)
  rw [projectiveMap_mk,partialPoint_of_ne hn,affine,C.inclusion_ratios h hn]

end Chart
end NcCubic.Paper.Fibres
