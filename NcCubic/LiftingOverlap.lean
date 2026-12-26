/- Compatibility of corrections on arbitrary chart overlaps. -/
module
public import NcCubic.LiftingCorrect

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
set_option maxHeartbeats 600000
variable {n d q : ℕ} {I : (P n).IdealSheafData} {F h : A0 n d}

theorem change_coeff (V : (P n).affineOpens) (j k : Fin (n+1))
    (a : V.1 ≤ coordinateOpen j) (b : V.1 ≤ coordinateOpen k)
    (s : Γ(line n d,V.1)) (hs : coeff d k b s ∈ (I.ideal V)^q) :
    coeff d j a s ∈ (I.ideal V)^q := by
  rw [← express d k b s,map_smul,smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hs

theorem restrict_correct (V : (P n).affineOpens) (j k : Fin (n+1))
    (a : V.1 ≤ coordinateOpen j) (b : V.1 ≤ coordinateOpen k)
    {c : Γ(P n,coordinateOpen k)} (hc : Correct I F q h k c) :
    res a (loc d j h) - res a (loc d j F) * res b c ∈ (I.ideal V)^q := by
  have hx : res b (loc d k h - loc d k F * c) ∈ (I.ideal V)^q :=
    res_mem (I := I^q) (U := aff k) (V := V) b hc
  rw [map_sub,map_mul,loc_res,loc_res,mul_comm _ (res b c),← smul_eq_mul,
    ← map_smul,← map_sub] at hx
  rw [loc_res,loc_res,mul_comm _ (res b c),← smul_eq_mul,← map_smul,← map_sub]
  exact change_coeff V j k a b _ hx

theorem compatible (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (V : (P n).affineOpens) (j k : Fin (n+1))
    (a : V.1 ≤ coordinateOpen j) (b : V.1 ≤ coordinateOpen k)
    {c : Γ(P n,coordinateOpen j)} (hc : Correct I F (q+1) h j c)
    {e : Γ(P n,coordinateOpen k)} (he : Correct I F (q+1) h k e) :
    res a c - res b e ∈ (I.ideal V)^q := by
  apply (cancel_local I F hn hi j V a).mp
  have hs := (I.ideal V ^ (q+1)).sub_mem (restrict_correct V j k a b he)
    (restrict_correct V j j a a hc)
  rwa [sub_sub_sub_cancel_left,← mul_sub] at hs

end NcCubic.Paper.Lifting
