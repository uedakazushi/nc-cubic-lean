/- A-v66, equation pg-split-ambient-lift. The two cubic curves
impose incompatible conditions on the pencil of global lifts. -/
module
public import NcCubic.PaperObstruction

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives Geometry.AffineSmoothness
open Split (Coord Forms)
open Lifting (restriction polynomial loc aff Correct)
open scoped Lifting
attribute [local instance] Lifting.secAlg smooth centre_smooth
set_option maxHeartbeats 700000

variable (e : Coord ≃ Ind) {g : Forms} (hg : ResidualZero.FixedSmooth g)

/-- The cubic g + c F. -/
def pencil (c : ℂ) : Lifting.Homogeneous 5 3 := term e hg 1 + c • sum e hg

theorem pencil_eq (c : ℂ) :
    pencil e hg c = c • term e hg 0 + (1 + c) • term e hg 1 := by
  rw [pencil, sum, smul_add, add_smul, one_smul, add_left_comm]

theorem polynomial_pencil (c : ℂ) :
    polynomial (pencil e hg c) = G e hg + c • F e hg := by
  rw [pencil, map_add, map_smul]

theorem pencil_iff (h : Lifting.Homogeneous 5 3) :
    restriction (F e hg) (polynomial h) = restriction (F e hg) (G e hg) ↔
      ∃! c : ℂ, h = pencil e hg c := by
  rw [← sub_eq_zero, ← map_sub, Lifting.restriction_zero _ (ne e hg)]
  have cond (c : ℂ) : c • F e hg = polynomial h - G e hg ↔ h = pencil e hg c := by
    rw [← polynomial.injective.eq_iff, polynomial_pencil, eq_sub_iff_add_eq, add_comm, eq_comm]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (cond c).mp hc, ?_⟩
    exact fun d hd => smul_left_injective ℂ (ne e hg) (((cond d).mpr hd).trans hc.symm)
  · rintro ⟨c, hc, _⟩
    exact ⟨c, (cond c).mpr hc⟩

theorem pencil_correct (c : ℂ) (j : Ind) :
    normal j (pencil e hg c).val ∈ ((I e hg).ideal (aff j))^3 ↔
      Correct (I e hg) (F e hg) 3 (G e hg) j
        (coefficientMap (Lifting.base 5) (coordinateOpen j) (-c)) := by
  rw [← local_mem, polynomial_pencil, Lifting.loc_add, Lifting.loc_csmul,
    Lifting.atOpen_scalar, Correct, map_neg, mul_neg, sub_neg_eq_add, mul_comm]

/-- Vanishing to order three along a chosen component on its three
standard charts determines the parameter of the lift. -/
theorem pencil_component (s : Fin 2) (c : ℂ) :
    (∀ i, normal (xy e s i) (pencil e hg c).val ∈
      ((I e hg).ideal (aff (xy e s i)))^3) ↔ c = -number s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Lifting.Solution.exists_of_along (ne e hg) (inside e hg)
      (q := 2) (h := G e hg) (triple e hg)
    obtain ⟨x⟩ := (inferInstance : Nonempty (curve hg s))
    obtain ⟨i, hi⟩ := on_axis e hg x
    rw [← pt_immersion e hg s x] at hi
    have hv := Lifting.Solution.evaluate (ne e hg) (inside e hg) (positive e hg) (by decide)
      ht (xy e s i) (pt e hg s x) hi (number s) (correction e hg s i)
    have hw := Lifting.Solution.evaluate (ne e hg) (inside e hg) (positive e hg) (by decide)
      ht (xy e s i) (pt e hg s x) hi (-c) ((pencil_correct e hg c _).mp (h i))
    exact (neg_eq_iff_eq_neg.mp (hw.symm.trans hv))
  · rintro rfl i
    rw [pencil_correct, neg_neg]
    exact correction e hg s i

theorem pencil_requirements (c : ℂ) :
    ((∀ i, normal (xy e 0 i) (pencil e hg c).val ∈
      ((I e hg).ideal (aff (xy e 0 i)))^3) ↔ c = 0) ∧
    ((∀ i, normal (xy e 1 i) (pencil e hg c).val ∈
      ((I e hg).ideal (aff (xy e 1 i)))^3) ↔ c = -1) := by
  rw [pencil_component, pencil_component]
  simp [number]

end NcCubic.Paper.SplitLift
