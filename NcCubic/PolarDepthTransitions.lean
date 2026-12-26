/- Arbitrary finite-order lifts of the transition law. -/
module
public import NcCubic.PolarDepthCorrection
public import NcCubic.PolarDepthExpand

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} {L : Stage D k}

theorem Correction.lift {B : L.Defect} (C : Correction B) (hk : 0 < k) :
    Nonempty (Stage D (k+1)) := by
  let G (i j : ι) := (L.s i ^ 2 * L.s j ^ 2 - F.form^k * C.c i j) * L.g i j
  refine ⟨L.expand (l := k+1) (by have := L.large; omega) G ?_ ?_ ?_⟩
  · intro i j
    rw [show 6*L.E = (L.E*2+L.E*2)+2*L.E by omega]
    apply IsHomogeneous.mul _ (L.hg i j)
    apply (((L.hs i).pow 2).mul ((L.hs j).pow 2)).sub
    rw [show L.E*2+L.E*2 = 3*k+(4*L.E-3*k) by have := L.large; omega]
    exact (F.homogeneous.pow k).mul (C.homogeneous i j)
  · intro i j
    have hf : red F.form (F.form ^ k) = 0 := (zero_iff _ _).mpr (dvd_pow_self _ hk.ne')
    simp only [G,map_mul,map_sub,hf,zero_mul,sub_zero]
  · intro i j l
    have he : red F.form (L.g l i * L.g i l) = red F.form (L.s i ^ 2 * L.s l ^ 2) := by
      rw [map_mul,L.mod_transition hk,L.mod_diagonal,map_mul,map_pow,map_pow]
    rw [show (L.s j ^ 3)^2 = (L.s j ^ 2)^3 by ring]
    exact expand_equation hk (B.formula i j l) (reduce hk (L.transition i j l)) he
      (C.formula i j l)

theorem exists_stage (D : Atlas F ι) : ∀ k : ℕ, 0 < k → Nonempty (Stage D k)
  | 0, hk => by omega
  | 1, _ => ⟨first D⟩
  | k+2, _ => by
    obtain ⟨L⟩ := exists_stage D (k+1) (by omega)
    obtain ⟨B⟩ := L.has_defect
    obtain ⟨C⟩ := B.has_correction (by omega)
    exact C.lift (by omega)

end NcCubic.Paper.Polar.Formal.Stage
