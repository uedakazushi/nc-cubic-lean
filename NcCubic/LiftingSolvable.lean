/- The solutions with correction zero and their ambiguity. -/
module
public import NcCubic.LiftingSolution

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
attribute [local instance] secAlg
set_option maxHeartbeats 600000
variable {n d q : ℕ} {I : (P n).IdealSheafData} {F h g : A0 n d} {t u : Sec (I^q)}

theorem solution_zero (hi : Inside I F) :
    Solution I F q h 0 ↔ Vanishes I (q+1) h := by
  constructor
  · intro hs j
    obtain ⟨b,hb,he⟩ := hs j
    have hm : b ∈ (I.ideal (aff j))^q := by
      change b ∈ (I^q).ideal (aff j)
      rw [← Scheme.IdealSheafData.ker_subschemeι_app]
      exact hb.trans (map_zero _)
    have hp : loc d j F * b ∈ (I.ideal (aff j))^(q+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (loc_mem I F hi j) hm
    exact ((I.ideal (aff j)^(q+1)).sub_mem_iff_left hp).mp he
  · intro hv j
    refine ⟨0,by unfold Rep; rw [map_zero,map_zero],?_⟩
    unfold Correct
    rw [mul_zero,sub_zero]
    exact hv j

theorem Solution.along (hs : Solution I F q h t) (hn : F ≠ 0) :
    Along I F (q+1) (restriction F h) :=
  (correct_iff I F _ h hn).mpr fun j => by
    obtain ⟨b,_,he⟩ := hs j
    exact ⟨b,he⟩

theorem Solution.compare (hs : Solution I F q h t) (hs' : Solution I F q g u)
    (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (e : restriction F h = restriction F g) :
    ∃ c : ℂ, h = g + c • F ∧ t = u + scalar (projection (I^q)) c := by
  obtain ⟨c,hc⟩ := (restriction_zero F hn (h-g)).mp (by rw [map_sub,e,sub_self])
  have hh : h = g + c • F := by rw [hc,add_sub_cancel]
  refine ⟨c,hh,?_⟩
  rw [hh] at hs
  exact Solution.unique hn hi hs (hs'.add (Solution.constant I F q c))

theorem Solution.subtract (hs : Solution I F q h t)
    (c : ℂ) (e : t = scalar (projection (I^q)) c) (hi : Inside I F) :
    Vanishes I (q+1) (h-c • F) := by
  have h' := hs.add (Solution.constant I F q (-c))
  rw [neg_smul,map_neg,e,add_neg_cancel,← sub_eq_add_neg] at h'
  exact (solution_zero hi).mp h'

theorem restricts_injective (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    [Nonempty I.subscheme] (hq : 1 ≤ q)
    (hh : Vanishes I (q+1) h) (hg : Vanishes I (q+1) g)
    (he : restriction F h = restriction F g) : h = g := by
  obtain ⟨c,hc,he'⟩ := ((solution_zero hi).mpr hh).compare ((solution_zero hi).mpr hg) hn hi he
  have : Nonempty (I^q).subscheme := Nonempty.map (underlying I q hq) inferInstance
  have : Nonempty (⊤ : (I^q).subscheme.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  rw [zero_add] at he'
  have hz := (scalar (projection (I^q))).injective (he'.symm.trans (map_zero _).symm)
  rw [hc,hz,zero_smul,add_zero]

end NcCubic.Paper.Lifting
