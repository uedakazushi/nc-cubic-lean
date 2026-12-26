/- A local lift and the coefficient needed to correct a global one. -/
module
public import NcCubic.LiftingJets
public import NcCubic.LiftingChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
set_option maxHeartbeats 700000

variable {n d : ℕ} (I : (P n).IdealSheafData) (F : A0 n d) (r : ℕ)
    (h : A0 n d) (j : Fin (n+1))

def Correct (b : Γ(P n,coordinateOpen j)) : Prop :=
  loc d j h - loc d j F * b ∈ (I.ideal (aff j))^r

abbrev portion (j : Fin (n+1)) (h : A0 n d) :=
  (line n d).presheaf.map (homOfLE (le_top : coordinateOpen j ≤ ⊤)).op h

theorem correct_iff (hn : F ≠ 0) :
    Along I F r (restriction F h) ↔ ∀ i, ∃ b, Correct I F r h i b := by
  have he (i : Fin (n+1)) :
      (onDivisor (line n d) F).presheaf.map (homOfLE (le_top : coordinateOpen i ≤ ⊤)).op
        (restriction F h) = (unitMap F).app (coordinateOpen i) (portion i h) :=
    (Scheme.Modules.Hom.app_presheaf_map (unitMap F) (homOfLE le_top) h).symm
  constructor
  · intro ht i
    obtain ⟨a,ha,heq⟩ := ht i
    rw [he i] at heq
    have hs := (local_zero (line n d) F hn (coordinateOpen i)
      (portion i h - a • generator d i le_rfl)).mp (by rw [map_sub,heq,sub_self])
    obtain ⟨b,hb⟩ := hs
    refine ⟨b,?_⟩
    have hk := congrArg (coeff d i le_rfl) hb
    rw [map_smul,smul_eq_mul,map_sub,coeff_generator,mul_comm] at hk
    change loc d i F * b = loc d i h - a at hk
    unfold Correct
    rwa [hk,sub_sub_cancel]
  · intro ht i
    obtain ⟨b,hb⟩ := ht i
    let a := loc d i h - loc d i F * b
    refine ⟨a,hb,?_⟩
    rw [he i,eq_comm,← sub_eq_zero,← map_sub]
    refine (local_zero (line n d) F hn (coordinateOpen i) _).mpr ⟨b,?_⟩
    apply (coeff d i le_rfl).injective
    rw [map_smul,smul_eq_mul,map_sub,coeff_generator]
    change b * loc d i F = loc d i h - (loc d i h - loc d i F * b)
    rw [sub_sub_cancel,mul_comm]

end NcCubic.Paper.Lifting
