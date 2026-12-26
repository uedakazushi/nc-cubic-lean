/- Raising all principal coordinate denominators by a common power. -/
module
public import NcCubic.PolarDepthAtlas

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal.Stage
open MvPolynomial Family
variable {N k l : ℕ} {F : Equation N ℂ} {ι : Type} {D : Atlas F ι} (L : Stage D k)

def expand (hl : 3*l ≤ 3*L.E) (G : ι → ι → S N)
    (hG : ∀ i j, (G i j).IsHomogeneous (6*L.E))
    (h0 : ∀ i j, red F.form (G i j) = red F.form (L.s i^2 * L.s j^2 * L.g i j))
    (hr : ∀ i j a, red (F.form^l) (G i j * G j a) =
      red (F.form^l) ((L.s j ^ 3) ^ 2 * G i a)) : Stage D l where
  E := 3*L.E
  large := hl
  above := by have := L.above; omega
  s i := L.s i ^ 3
  u i := L.s i ^ 2 * L.u i
  hs i := by rw [mul_comm]; exact (L.hs i).pow 3
  hu i := by
    have := L.above
    rw [show 3*L.E-D.d = L.E*2+(L.E-D.d) by omega]
    exact ((L.hs i).pow 2).mul (L.hu i)
  rel i := by rw [mul_assoc,← L.rel,pow_succ]
  cover := L.cover.power 3
  g := G
  hg := by rw [show 2*(3*L.E) = 6*L.E by omega]; exact hG
  initial i j := by
    rw [h0,map_mul,L.initial,← map_mul]
    apply congrArg (red F.form)
    ring
  transition := hr

def inflate : Stage D k :=
  L.expand (l := k) (by have := L.large; omega)
    (fun i j => L.s i ^ 2 * L.s j ^ 2 * L.g i j)
    (fun i j => by
      rw [show 6*L.E = L.E*2 + L.E*2 + 2*L.E by omega]
      exact (((L.hs i).pow 2).mul ((L.hs j).pow 2)).mul (L.hg i j))
    (fun _ _ => rfl) (fun i j a => by
      let q := red (F.form ^ k)
      calc
        _ = q ((L.s i ^ 2 * L.s j ^ 4 * L.s a ^ 2) * (L.g i j * L.g j a)) := by
          apply congrArg q
          ring
        _ = _ := by
          rw [map_mul]
          unfold q
          rw [L.transition,← map_mul]
          apply congrArg _
          ring)

end NcCubic.Paper.Polar.Formal.Stage
